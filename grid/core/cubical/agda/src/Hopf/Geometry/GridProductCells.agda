{-# OPTIONS --safe --cubical #-}
module Hopf.Geometry.GridProductCells where

-- An actual product-poset coordinate change.  No face witnesses are
-- identified by conversion: the inverse laws use their ordinary hProps.
open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-assoc)
import Cubical.Data.Nat.Order as O
import Cubical.Data.FinData as F
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Unit using (tt)
open import Hopf.Geometry.GridCells
open import Hopf.Geometry.GridBoxes
open import Hopf.Geometry.GridBoxCuts using (head-box)

join : {N m n : ℕ} → Cell N m → Cell N n → Cell N (m + n)
join {m = zero} p q = q
join {m = suc m} p q = head p ∷ join (tail p) q

take : {N n : ℕ} (m : ℕ) → Cell N (m + n) → Cell N m
take zero p = []
take (suc m) p = head p ∷ take m (tail p)

drop : {N n : ℕ} (m : ℕ) → Cell N (m + n) → Cell N n
drop zero p = p
drop (suc m) p = drop m (tail p)

take-join : {N m n : ℕ} (p : Cell N m) (q : Cell N n) → take m (join p q) ≡ p
take-join [] q = refl
take-join (x ∷ p) q = cong (x ∷_) (take-join p q)

drop-join : {N m n : ℕ} (p : Cell N m) (q : Cell N n) → drop m (join p q) ≡ q
drop-join {m = zero} p q = refl
drop-join {m = suc m} p q = drop-join (tail p) q

join-split : {N n : ℕ} (m : ℕ) (p : Cell N (m + n)) → join (take m p) (drop m p) ≡ p
join-split zero p = refl
join-split (suc m) (x ∷ p) = cong (x ∷_) (join-split m p)

grid-product-iso : (N m n : ℕ) → Iso (Cell N m × Cell N n) (Cell N (m + n))
Iso.fun (grid-product-iso N m n) p = join (fst p) (snd p)
Iso.inv (grid-product-iso N m n) p = take m p , drop m p
Iso.sec (grid-product-iso N m n) = join-split m
Iso.ret (grid-product-iso N m n) p i = take-join (fst p) (snd p) i , drop-join (fst p) (snd p) i

face-join : {N m n : ℕ} {p p' : Cell N m} {q q' : Cell N n} →
  Face p p' → Face q q' → Face (join p q) (join p' q')
face-join {m = zero} h k = k
face-join {m = suc m} h k = fst h , face-join (snd h) k

face-unjoin : {N m n : ℕ} {p p' : Cell N m} {q q' : Cell N n} →
  Face (join p q) (join p' q') → Face p p' × Face q q'
face-unjoin {m = zero} h = tt , h
face-unjoin {m = suc m} h =
  (fst h , fst (face-unjoin {m = m} (snd h))) , snd (face-unjoin {m = m} (snd h))

face-take : {N m n : ℕ} {p q : Cell N (m + n)} → Face p q → Face (take m p) (take m q)
face-take {m = zero} h = tt
face-take {m = suc m} h = fst h , face-take {m = m} (snd h)

face-drop : {N m n : ℕ} {p q : Cell N (m + n)} → Face p q → Face (drop m p) (drop m q)
face-drop {m = zero} h = h
face-drop {m = suc m} h = face-drop {m = m} (snd h)

face-product-iso : {N m n : ℕ} (p p' : Cell N m) (q q' : Cell N n) →
  Iso (Face p p' × Face q q') (Face (join p q) (join p' q'))
Iso.fun (face-product-iso p p' q q') h = face-join (fst h) (snd h)
Iso.inv (face-product-iso p p' q q') = face-unjoin
Iso.sec (face-product-iso p p' q q') h = face-prop (join p q) (join p' q') _ h
Iso.ret (face-product-iso p p' q q') h = isProp× (face-prop p p') (face-prop q q') _ h

join-rank : {N m n : ℕ} (p : Cell N m) (q : Cell N n) → rank (join p q) ≡ rank p + rank q
join-rank {m = zero} p q = refl
join-rank {m = suc m} p q =
  cong (line-rank (head p) +_) (join-rank (tail p) q) ∙
  +-assoc (line-rank (head p)) (rank (tail p)) (rank q)

split-rank : {N n : ℕ} (m : ℕ) (p : Cell N (m + n)) →
  rank (take m p) + rank (drop m p) ≡ rank p
split-rank m p = sym (join-rank (take m p) (drop m p)) ∙ cong rank (join-split m p)

left-axis : (m n : ℕ) → F.Fin m → F.Fin (m + n)
left-axis zero n ()
left-axis (suc m) n F.zero = F.zero
left-axis (suc m) n (F.suc i) = F.suc (left-axis m n i)

right-axis : (m : ℕ) {n : ℕ} → F.Fin n → F.Fin (m + n)
right-axis zero i = i
right-axis (suc m) i = F.suc (right-axis m i)

coordinate-join-left : {N m n : ℕ} (p : Cell N m) (q : Cell N n) (i : F.Fin m) →
  coordinate (join p q) (left-axis m n i) ≡ coordinate p i
coordinate-join-left {m = zero} p q ()
coordinate-join-left {m = suc m} p q F.zero = refl
coordinate-join-left {m = suc m} p q (F.suc i) = coordinate-join-left (tail p) q i

coordinate-join-right : {N m n : ℕ} (p : Cell N m) (q : Cell N n) (i : F.Fin n) →
  coordinate (join p q) (right-axis m i) ≡ coordinate q i
coordinate-join-right {m = zero} p q i = refl
coordinate-join-right {m = suc m} p q i = coordinate-join-right (tail p) q i

box-product : {N m n : ℕ} → Box N m → Box N n → Box N (m + n)
box-product {m = zero} b c = c
box-product {m = suc m} b c = head-box (b F.zero) (box-product (λ i → b (F.suc i)) c)

member-join : {N m n : ℕ} (b : Box N m) (c : Box N n) (p : Cell N m) (q : Cell N n) →
  Member b p → Member c q → Member (box-product b c) (join p q)
member-join {m = zero} b c p q h k = k
member-join {m = suc m} b c p q h k F.zero = h F.zero
member-join {m = suc m} b c p q h k (F.suc i) =
  member-join (λ j → b (F.suc j)) c (tail p) q (λ j → h (F.suc j)) k i

member-unjoin : {N m n : ℕ} (b : Box N m) (c : Box N n) (p : Cell N m) (q : Cell N n) →
  Member (box-product b c) (join p q) → Member b p × Member c q
member-unjoin {m = zero} b c p q h = (λ ()) , h
member-unjoin {m = suc m} b c p q h =
  (λ { F.zero → h F.zero ; (F.suc i) → fst rest i }) , snd rest
  where
  rest = member-unjoin (λ j → b (F.suc j)) c (tail p) q (λ j → h (F.suc j))

member-product-iso : {N m n : ℕ} (b : Box N m) (c : Box N n) (p : Cell N m) (q : Cell N n) →
  Iso (Member b p × Member c q) (Member (box-product b c) (join p q))
Iso.fun (member-product-iso b c p q) h = member-join b c p q (fst h) (snd h)
Iso.inv (member-product-iso b c p q) = member-unjoin b c p q
Iso.sec (member-product-iso b c p q) h = member-prop (box-product b c) (join p q) _ h
Iso.ret (member-product-iso b c p q) h = isProp× (member-prop b p) (member-prop c q) _ h
