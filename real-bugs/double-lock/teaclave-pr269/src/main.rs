use std::collections::HashMap;
use std::sync::{Arc, RwLock};
use std::thread;

struct Server {
    db_handler: Arc<RwLock<HashMap<String, String>>>,
}

impl Server {
    fn new() -> Self {
        let mut m = HashMap::new();
        m.insert("k".to_string(), "v".to_string());
        Self {
            db_handler: Arc::new(RwLock::new(m)),
        }
    }

    // Reproduces apache/teaclave-sgx-sdk#269:
    // Holds `db_read` guard across another `db.read().unwrap().get(...)`.
    #[inline(never)]
    fn db_get(&self, key: &str) -> String {
        let db = self.db_handler.clone();
        let _db_read = db.read().unwrap();
        let out = match db.read().unwrap().get(key) {
            Some(v) => v.clone(),
            None => String::new(),
        };
        out
    }

    #[inline(never)]
    fn db_put(&self, key: String, val: String) {
        self.db_handler.write().unwrap().insert(key, val);
    }
}

fn main() {
    let srv = Arc::new(Server::new());
    let s1 = Arc::clone(&srv);
    let s2 = Arc::clone(&srv);
    let t1 = thread::spawn(move || {
        let _ = s1.db_get("k");
    });
    let t2 = thread::spawn(move || {
        s2.db_put("k".to_string(), "v2".to_string());
    });
    let _ = t1.join();
    let _ = t2.join();
}
