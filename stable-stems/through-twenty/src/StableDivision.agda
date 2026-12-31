{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module StableDivision where

-- Halving on π₄₇ through π₆₆ of the twelfth fibre. One extra
-- degree of comparison gives uniqueness through π₆₅.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_; +-comm)
open import Cubical.Data.Nat.Order
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'; ·π')
open import AdamsTerms using (H)
open import BinaryTowerLES using (V; module Op)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInjective; isSurjective)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; 0ₕ∙)
open import AdamsExtension using (Stage)
open import StableProfiles
open import StableTower using (T₁₂; x₁₁; x₁₂; module Step₁₂)
open import StableBottom using (hit₁₂)
import StableTerminal as Terminal
import StableTerminalDetection as Detect
import StableConeRange as Low
import AdamsDoubleReadout as Read
import SuspendedSteenrod as Suspend
import MooreClass as Class
import SteenrodMooreComparison as Comparison
import RepresentedSteenrodBasis as Universal
import StableHalving as Half
open IsGroupHom

Divides : ℕ → Pointed₀ → Type
Divides k X = (z : π' (suc k) X) → T.∥ Σ[ t ∈ π' (suc k) X ] ·π' k t t ≡ z ∥₁

module From (s : Stage 32 34 P10 P11 R11) (v : Step₁₂.Choice s) where
  module M = Terminal.At s v using (X; x; finite; connected)
  open M using (X; x)
  private module E = Class.At 44 X x using (S; C; q; a; Extension; exists; module Class)
  module L = Low.At s v using (suspended; cone; target)
  module D = Detect.AtTower s v using (test; full; square-zero)
  module A = Suspend.Above 45 X x using (square; onto; kernel)
  private
    module K = Comparison.Cone 46 X E.a (L.suspended 13 ≤-refl) using (module Class)
    module J = Half.At 32 X M.connected M.finite using (module Range; module M)
  Hit = Read.At.Hit 44 X x

  private module Witness (hit : Hit) (w : E.Extension) where
    f = fst w
    y = ST.∣ f ∣₂
    square = E.Class.square y (snd w) hit
      (Suspend.Bottom.spans 46 E.S E.a (A.onto 0 (D.full 0 zero-≤)))
      (A.square D.square-zero)
    module B = K.Class y (snd w) square using (onto; mono)
    g : (d : ℕ) → AbGroupHom (H (Class.At.Target 44 X x) d) (H E.C d)
    g d = coHomHom∙ {G = ℤ/2} d f
    abstract
      high : (r : ℕ) → r ≤ 20 → isSurjective (g (47 + r))
      high r h = Universal.At.Class.full 46 r (suc-≤-suc (≤-trans h (26 , refl))) f y refl
        (B.onto 20 (λ i b → A.onto i (D.full i b)) r h)

      faithful : (r : ℕ) → r ≤ 21 → isInjective (g (47 + r))
      faithful r h = Universal.At.Class.faithful 46 r (suc-≤-suc (≤-trans h (25 , refl))) f y refl
        (B.mono 21 (λ i b z p → D.test i b z (A.kernel i z p)) r h)

      onto : (i : ℕ) → i ≤ 33 → isSurjective (g (2 + (i + 32)))
      onto i h = subst (λ k → isSurjective (g (2 + k))) (+-comm 32 i)
        (Low.interval (λ j → isSurjective (g (34 + j))) 20
          (λ j b z → T.∣ 0ₕ∙ _ , pres1 (snd (g (34 + j))) ∙ sym (L.cone j b z) ∣₁)
          high i h)

      mono : (i : ℕ) → i ≤ 33 → isInjective (g (3 + (i + 32)))
      mono i h = subst (λ k → isInjective (g (3 + k))) (+-comm 32 i)
        (Low.interval (λ j → isInjective (g (34 + j))) 21
          (λ j b z _ → L.target j b z) faithful (suc i) (suc-≤-suc h))

    abstract
      all : (r : ℕ) → r ≤ 19 → Divides (14 + (r + 32)) X
      all r h = J.Range.spheres (11 + r) 11
        (≤-+ˡ {k = 17} (≤-+ʳ {k = 32} h)) f
        (<→≢ (≤-+ˡ {k = 16} (≤-+ʳ {k = 32} zero-≤)))
        (λ i p → onto i (≤-trans p (≤-+ˡ {k = 14} h)))
        (λ i p → mono i (≤-trans p (≤-+ˡ {k = 14} h)))

      unique : (r : ℕ) → r ≤ 18 → Op.Odd (V (14 + (r + 32)) X)
      unique r h = J.M.cancel (14 + (r + 32))
        (≤-+ˡ {k = 17} (≤-+ʳ {k = 32} (≤-trans h ≤-sucℕ)))
        (J.Range.vanishing (12 + r) 11
          (≤-+ˡ {k = 18} (≤-+ʳ {k = 32} h)) f
          (<→≢ (≤-+ˡ {k = 16} (≤-+ʳ {k = 32} (zero-≤ {n = suc r}))))
          (λ i p → onto i (≤-trans p (≤-+ˡ {k = 15} h)))
          (λ i p → mono i (≤-trans p (≤-+ˡ {k = 15} h))))

  abstract
    cancels : Hit → (r : ℕ) → r ≤ 18 → Op.Odd (V (14 + (r + 32)) X)
    cancels h r p z e = T.rec (ST.squash₂ _ _) (λ w → Witness.unique h w r p z e) E.exists

    divides : Hit → (r : ℕ) → r ≤ 19 → Divides (14 + (r + 32)) X
    divides h r p z = T.rec T.squash₁ (λ w → Witness.all h w r p z) E.exists

abstract
  positive : (t : T₁₂) (r : ℕ) → r ≤ 19 → Divides (14 + (r + 32)) (fst (x₁₂ t))
  positive t = From.divides (x₁₁ (fst t)) (snd t) (hit₁₂ t)

  odd : (t : T₁₂) (r : ℕ) → r ≤ 18 → Op.Odd (V (14 + (r + 32)) (fst (x₁₂ t)))
  odd t = From.cancels (x₁₁ (fst t)) (snd t) (hit₁₂ t)
