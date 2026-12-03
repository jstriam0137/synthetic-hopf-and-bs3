{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Geometry.ColoredJoinCells where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rCancel)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Empty as E using (⊥)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Sigma using (_×_)
import Cubical.Data.Sum.Base as Sum
open Sum using (_⊎_)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.HITs.Pushout.Base using (Pushout; inl; inr; push)
open import Cubical.HITs.Susp.Base using (Susp∙; merid)
import Cubical.HITs.SmashProduct.Base as Sm
open import HopfInvariantOne.Geometry.ColoredJoinSkeleton

Colors = List Type₀
Face : Colors → ℕ → Type₀
Face [] s = ⊥
Face (P ∷ ps) zero = Face ps zero ⊎ Unit
Face (P ∷ ps) (suc s) = Face ps (suc s) ⊎ Face ps s

parameter : (ps : Colors) (s : ℕ) → Face ps s → Type₀
parameter (P ∷ ps) zero (Sum.inl u) = parameter ps zero u
parameter (P ∷ ps) zero (Sum.inr tt) = P
parameter (P ∷ ps) (suc s) (Sum.inl u) = parameter ps (suc s) u
parameter (P ∷ ps) (suc s) (Sum.inr u) = parameter ps s u × P

Disk : ℕ → Type₀
Disk zero = Unit
Disk (suc s) = Pushout {A = Disk s} (λ a → a) (λ _ → tt)

cell : (ps : Colors) (s : ℕ) (u : Face ps s) → parameter ps s u → Disk s → Stage (skeleton ps) (suc s)
cell (P ∷ ps) zero (Sum.inl u) z h = inl (cell ps zero u z h)
cell (P ∷ ps) zero (Sum.inr tt) p h = inr p
cell (P ∷ ps) (suc s) (Sum.inl u) z h = inl (cell ps (suc s) u z h)
cell (P ∷ ps) (suc s) (Sum.inr u) (z , p) (inl h) = inl (step (skeleton ps) (suc s) (cell ps s u z h))
cell (P ∷ ps) (suc s) (Sum.inr u) (z , p) (inr tt) = inr p
cell (P ∷ ps) (suc s) (Sum.inr u) (z , p) (push h i) = push (cell ps s u z h , p) i

zero-empty : (ps : Colors) → Stage (skeleton ps) 0 → ⊥
zero-empty [] x = x
zero-empty (P ∷ ps) x = x
plus : Type₀ → Pointed₀
plus P = (P ⊎ Unit) , Sum.inr tt

module WithColor (Z : Pointed₀) (P : Type₀) where
  K : Pointed₀
  K = Sm.Smash Z (plus P) , Sm.baser
  target = Susp∙ (typ K)
  unit : typ K → pt target ≡ pt target
  unit x = merid x ∙ sym (merid (pt K))
  letter : P → typ Z → pt target ≡ pt target
  letter p x = unit (Sm.proj x (Sum.inl p))
  based : (p : P) → refl ≡ letter p (pt Z)
  based p = sym (rCancel (merid (pt K))) ∙ cong unit (sym (Sm.gluer (Sum.inl p)))

chart : (ps : Colors) (s : ℕ) → Face ps s → Pointed₀
chart (P ∷ ps) zero (Sum.inl u) = chart ps zero u
chart (P ∷ ps) zero (Sum.inr tt) = plus P
chart (P ∷ ps) (suc s) (Sum.inl u) = chart ps (suc s) u
chart (P ∷ ps) (suc s) (Sum.inr u) = WithColor.target (chart ps s u) P

vertex : (ps : Colors) (P : Type₀) → Relative (skeleton (P ∷ ps)) 0 (plus P)
value (vertex ps P) (inl a) = Sum.inr tt
value (vertex ps P) (inr p) = Sum.inl p
value (vertex ps P) (push (a , p) i) = E.rec {A = Sum.inr tt ≡ Sum.inl p} (zero-empty ps a) i
null (vertex ps P) ()

projection : (ps : Colors) (s : ℕ) (u : Face ps s) → Relative (skeleton ps) s (chart ps s u)
projection (P ∷ ps) zero (Sum.inl u) = Keep.track (skeleton ps) P 0 _ (projection ps 0 u)
projection (P ∷ ps) zero (Sum.inr tt) = vertex ps P
projection (P ∷ ps) (suc s) (Sum.inl u) = Keep.track (skeleton ps) P (suc s) _ (projection ps (suc s) u)
projection (P ∷ ps) (suc s) (Sum.inr u) = Cone.track (skeleton ps) P s _ W.target (projection ps s u) W.letter W.based
  where module W = WithColor (chart ps s u) P
