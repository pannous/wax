cd "$(dirname "$0")"; bash export.sh > export.log 2>&1; echo "exit $?" >> export.log; cut -c1-300 export.log
