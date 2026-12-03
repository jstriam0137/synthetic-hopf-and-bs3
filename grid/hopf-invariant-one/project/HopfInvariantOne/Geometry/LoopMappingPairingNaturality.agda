{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.LoopMappingPairingNaturality where

-- Naturality of the constructed curried pairing. Both input maps, the
-- output map and the original pointed square are retained at every
-- loop count, including the explicit degree shift of the target group.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat
open import Cubical.Homotopy.Loopspace using (Ω; Ω^_; Ω→; Ω^→; Ω→∘∙)
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Serre.LoopPairingNaturality as One
import HopfInvariantOne.Geometry.SmashFactorNaturality as F
import HopfInvariantOne.Geometry.LoopMappingTranspose as T
import HopfInvariantOne.Geometry.LoopMappingPairing as P
import HopfInvariantOne.Geometry.IteratedLoopHomotopyShift as Shift
import HopfInvariantOne.Geometry.IteratedLoopShiftNaturality as ShiftN
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap)
open import HopfInvariantOne.Geometry.CanonicalLoopLES using (πAbMap-square)

private variable ℓ : Level

iterate : {A B D : Pointed ℓ} (m : ℕ) (q : A →∙ (B →∙ D ∙))
  → (Ω^ m) A →∙ (B →∙ (Ω^ m) D ∙)
iterate zero q = q
iterate (suc m) q = One.loop-curried (iterate m q)

agrees : {A B D : Pointed ℓ} (m : ℕ) (q : A →∙ (B →∙ D ∙))
  → T.Curried.lifted q m ≡ iterate m q
agrees zero q = ∘∙-idʳ q
agrees {B = B} {D = D} (suc m) q =
  ∘∙-assoc (T.one B ((Ω^ m) D)) (Ω→ (T.transpose m B D)) (Ω→ (Ω^→ m q))
  ∙ cong (T.one B ((Ω^ m) D) ∘∙_) (sym (Ω→∘∙ (T.transpose m B D) (Ω^→ m q)))
  ∙ cong One.loop-curried (agrees m q)

module Construction {A A' B B' D D' : Pointed ℓ}
  (f : A →∙ A') (g : B →∙ B') (h : D →∙ D')
  (q : A →∙ (B →∙ D ∙)) (r : A' →∙ (B' →∙ D' ∙))
  (square : post∘∙ B h ∘∙ q ≡ F.precompose-map g D' ∘∙ (r ∘∙ f)) where

  iterated-square : (m : ℕ)
    → post∘∙ B (Ω^→ m h) ∘∙ iterate m q
      ≡ F.precompose-map g ((Ω^ m) D') ∘∙ (iterate m r ∘∙ Ω^→ m f)
  iterated-square zero = square
  iterated-square (suc m) = One.loop-curried-post (Ω^→ m h) (iterate m q)
    ∙ cong One.loop-curried (iterated-square m)
    ∙ One.loop-curried-second g (iterate m r ∘∙ Ω^→ m f)
    ∙ cong (F.precompose-map g ((Ω^ (suc m)) D') ∘∙_)
        (One.loop-curried-first (Ω^→ m f) (iterate m r))

  lifted-square : (m : ℕ)
    → post∘∙ B (Ω^→ m h) ∘∙ T.Curried.lifted q m
      ≡ F.precompose-map g ((Ω^ m) D') ∘∙ (T.Curried.lifted r m ∘∙ Ω^→ m f)
  lifted-square m = cong (post∘∙ B (Ω^→ m h) ∘∙_) (agrees m q)
    ∙ iterated-square m
    ∙ cong (λ k → F.precompose-map g ((Ω^ m) D') ∘∙ (k ∘∙ Ω^→ m f)) (sym (agrees m r))

  at-loop : (m : ℕ) (x : typ ((Ω^ m) A))
    → Ω^→ m h ∘∙ T.Curried.lifted q m .fst x
      ≡ T.Curried.lifted r m .fst (Ω^→ m f .fst x) ∘∙ g
  at-loop m x = cong (λ k → k .fst x) (lifted-square m)

  pair-natural : (p n : ℕ) (x : πAb p A .fst) (y : πAb n B .fst)
    → πAbMap ((2 + p) + n) h .fst (P.Curried.pairing p n q x y)
      ≡ P.Curried.pairing p n r (πAbMap p f .fst x) (πAbMap n g .fst y)
  pair-natural p n = ST.elim (λ _ → isSetΠ λ _ → ST.isSetPathImplicit)
    (λ x y → ShiftN.iterated-natural-point (2 + p) n h
        (πAbMap n (T.Curried.lifted q (2 + p) .fst x) .fst y)
      ∙ cong (Shift.iterated (2 + p) n D' .fst .fst)
          (πAbMap-square n (T.Curried.lifted q (2 + p) .fst x)
            (T.Curried.lifted r (2 + p) .fst (Ω^→ (2 + p) f .fst x))
            g (Ω^→ (2 + p) h) (at-loop (2 + p) x) y))
