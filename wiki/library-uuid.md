# UUIDs  

Random version 4 UUIDs, checking and parsing them.  

```wax
use uuid
```

## Examples  

```wax
is_uuid(uuid())
```
→ `yes`  

```wax
count(uuid())
```
→ `36`  

```wax
is_uuid "not-a-uuid"
```
→ `no`  

```wax
uuid_parsed "123e4567-e89b-12d3-a456-426614174000"
```
→ `[18, 62, 69, 103, 232, 155, 18, 211, 164, 86, 66, 102, 20, 23, 64, 0]`  

Source: [lib/uuid.wax](https://github.com/pannous/wax/blob/main/lib/uuid.wax). Back to the [[library reference|library-reference]].  
