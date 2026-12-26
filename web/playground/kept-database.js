// The page's side of `database[k]` and the files programs write (host-files.js): the page alone opens their IndexedDB, gives
// each program's Worker what it holds as the Worker starts and keeps what the Worker tells it. A Worker never opens it: one
// blocked by its program inside a write would hold the database, and every other Worker's read would wait for it.
// Shared by the playground (playground.js) and built sites (site.js).

const DATABASE = { name: "wax", version: 2, stores: ["values", "files"] };
let openedDatabase; // the promise of the page's one connection

function database() {
	return openedDatabase ??= new Promise((resolve, reject) => {
		const opening = indexedDB.open(DATABASE.name, DATABASE.version);
		opening.onupgradeneeded = () => DATABASE.stores.filter(name => !opening.result.objectStoreNames.contains(name))
			.forEach(name => opening.result.createObjectStore(name));
		opening.onsuccess = () => {
			const opened = opening.result;
			opened.onversionchange = () => opened.close(); // a newer page may upgrade it
			opened.onclose = () => openedDatabase = undefined; // the browser closed it: opened anew
			resolve(opened);
		};
		opening.onerror = () => reject(opening.error);
	});
}

const requested = request => new Promise((resolve, reject) => {
	request.onsuccess = () => resolve(request.result);
	request.onerror = () => reject(request.error);
});

// everything kept: {values, files}, each its [key, value] entries; none of a store that cannot be read, loudly
async function keptInDatabase() {
	const entries = await Promise.all(DATABASE.stores.map(async name => {
		try {
			const store = (await database()).transaction(name).objectStore(name);
			const [keys, values] = await Promise.all([requested(store.getAllKeys()), requested(store.getAll())]);
			return [name, keys.map((key, index) => [key, values[index]])];
		} catch (failure) {
			console.error(`the ${name} kept in the database could not be read:`, failure);
			return [name, []];
		}
	}));
	return Object.fromEntries(entries);
}

// a change a Worker tells (host-files.js keepInDatabase): the store's value of the key, undefined to delete it
async function keepInDatabase({ store: name, key, value }) {
	try {
		const transaction = (await database()).transaction(name, "readwrite"), store = transaction.objectStore(name);
		const written = requested(value === undefined ? store.delete(key) : store.put(value, key));
		transaction.commit(); // now, so a page left right after keeps it
		await written;
	} catch (failure) {
		console.error(`${key} could not be kept in the database:`, failure);
	}
}
