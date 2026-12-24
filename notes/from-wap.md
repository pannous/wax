# Wax made of wap  

`scripts/from-wap.sh <wap folder> <wax folder>` makes this repository's files of wap's, its samples' and its wiki's  
main branches: copied, renamed, committed as "update from wap <sha8>". A file it writes is never edited here; what the  
rename gets wrong is mended in the script. `WAX_ONLY` at its top lists the files it leaves alone.  

## Addresses under the old name  
They stay until the new one works:  
- `https://wap.pannous.com`: the playground (README.md). Wax's own page is built for `wax.pannous.com`, which needs a  
  DNS entry `CNAME pannous.github.io`  
- `brew install pannous/tap/wap`: the Homebrew formula (README.md)  
- `github.com/pannous/wap-packages`: the package registry (README.md, wiki/use.md)  
- `warp.pannous.com`, `warp-assistant.pannous.workers.dev`, `github.com/pannous/warp`: warp's, the language before wap  

## Left behind  
`data/`, `probes/`, `OLD/`, warp's `.warp` files (`lib/interpret.warp`, `samples/algorithms/swap_sort.warp.bak`), the  
note of the move itself and the action that cloned the samples. `scripts/wap-census.warp` and `scripts/wap-size.warp`  
are wap's own programs in use: they are `scripts/wax-census.wax` and `scripts/wax-size.wax` here.  

## Machine-wide, shared on purpose  
The job slots (`scripts/job-slot.sh`, in warp's store): one count of heavy runs for the whole machine. Builds, caches,  
locks, seeds and the signing key (`~/.ssh/wax_certificates`) are Wax's own.  
