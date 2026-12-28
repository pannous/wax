from pathlib import Path
K = Path(__file__).parent / "knot"
def edit(name, *pairs):
    file = K / f"{name}.lean"; text = file.read_text()
    for old, new, count in pairs:
        assert text.count(old) == count, (name, old, text.count(old)); text = text.replace(old, new)
    file.write_text(text)
