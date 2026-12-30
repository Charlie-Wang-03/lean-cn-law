## Does an inspection waiver at registration carry over to periodic inspections?

Module `CnLaw.Semantics.Administrative.RoadTraffic.VehicleRegistration`, namespace `CnLaw.Semantics.Administrative.RoadTraffic.VehicleRegistration`.

[Road Traffic Safety Law of the People’s Republic of China](https://jtgl.beijing.gov.cn/jgj/jgxx/flfg/fl/205308/index.html) (`cn_04_044`), third amendment effective 2021-04-29.

The waiver applies only at application. Once registered and driven on the road, the same vehicle remains subject to periodic inspections.

| Provision | Conditions, effects and limits | Theorems |
| --- | --- | --- |
| 8(1) | An unregistered vehicle needed temporarily on the road requires a temporary permit. Obtaining it resolves the shortfall while the requirement still applies. | `temporary_permit_trigger`, `temporary_permit_missing` |
| 9(2) | The public security traffic authority has 5 working days from acceptance to complete its review. The limit is inclusive. Counts of 4 and 5 are timely, 6 is late and an unknown count remains unresolved. | `registration_review_window`, `registration_review_unknown` |
| 10(1) | Inspection at application is waived only for a new vehicle of the relevant model made by a producer recognized by the national motor vehicle product authority under national safety standards, with a passing factory inspection and a certificate. With the other conditions met, a missing certificate requires inspection. Uncertain certification leaves the result open. | `registration_exemption_iff`, `registration_inspection_required` |
| 11(2) | A properly mounted plate must also be legible and intact. A damaged, incomplete plate fails this check even when properly mounted. Intent is outside the test. | `motor_plate_compliance` |
| 13(1) | Registered vehicles used on public roads require periodic inspection, even after a waiver at registration. Within that scope, presenting the vehicle licence and compulsory third-party liability insurance policy obliges the station to inspect. Both duties hold even if the vehicle arrives on a flatbed or the mode of transport is unknown. If only presentation of the policy is uncertain, the periodic duty stands and the document trigger remains unresolved. | `periodic_vehicle_scope`, `inspection_station_trigger`, `exempt_new_car_later_inspection` |
| 14(3) | Reaching the scrapping threshold bars road use. Actual road use is a separate fact needed for prohibited conduct. Registration and a compliant plate cannot override the ban. | `retirement_road_use`, `registered_vehicle_still_barred` |
| 8 | `roadEntry` Motor vehicles need registration for ordinary road use. Check temporary permits separately. | `road_entry_results` |
| 9 | `registrationFile` Check all five document groups, issuance or reasons, review time, unauthorized plates and design control. Check identity, origin, factory or import documentation, tax payment or exemption and any other required evidence. The Act may except outsiders from the plate prohibition. The public security department of the State Council sets and supervises designs. | `registration_file_results` |
| 10 | `safetyAdmission` A waiver at application does not excuse approval below national safety standards. | `safety_admission_results` |
| 11 | `plateUse` Check all four road-use requirements, plate condition, intentional obstruction or defacement and seizure. | `plate_use_results` |
| 13 | `inspectionPractice` Check periodic scheduling, inspection, marks, social provision, designated sites and approved fees. Check use, capacity and age, extra conditions, the duty to issue a mark and State Council rulemaking. The site restriction for inspection requires local social provision. The repair restriction does not. Compare fees in fen. | `inspection_practice_results` |
| 14 | `scrapProcess` Check mandatory retirement criteria, prompt cancellation, road use and supervised dismantling. Distinguish safety and use criteria. Scrapped large passenger and freight vehicles and other commercial vehicles require dismantling under traffic supervision. | `scrap_process_results` |

Article 9 assumes acceptance and completed review. Starting rules and working-day calendars are resolved externally. The model does not time issuance. Article 13 reads the second sentence within the scope of the first. Incomplete documents alone establish no authority to refuse inspection or impose extra conditions. Inspection intervals and scrapping standards require separate checks.

Facts may be established, negated or unresolved. One confirmed negative defeats a conjunction. A single unknown with all other conditions satisfied leaves it unresolved. The model does not decide overall road eligibility, penalties or individual liability.
