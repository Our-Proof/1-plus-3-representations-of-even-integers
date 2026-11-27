// Reuse the independent full sieve and its evidence checks with one new matching profile.
const fs = require("node:fs");
const path = require("node:path");
const vm = require("node:vm");
const source = fs.readFileSync(path.join(__dirname, "r02_match_audit.js"), "utf8");
const definitions = source.split("if(typeof require")[0];
const oldTypes = "[[16,16],[18,13],[22,10],[28,7],[30,7],[31,6]]";
if (!definitions.includes(oldTypes) || !definitions.includes("j===0")) {
    throw new Error("Check the updated verifier's matching parameters");
}
const checked = definitions.replace(oldTypes, "[[18,14]]").replace("j===0", "false");
const audit = vm.runInNewContext(checked + "\naudit");
const incidence = fs.readFileSync(path.join(__dirname, "r02_primary_rows.b64"), "utf8").trim();
console.log(JSON.stringify(audit(incidence)));
