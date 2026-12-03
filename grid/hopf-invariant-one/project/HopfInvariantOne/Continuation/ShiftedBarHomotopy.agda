{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.ShiftedBarHomotopy where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans; ≤-sucℕ)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (Unit)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
open import HopfInvariantOne.Geometry.SphereSmashProjectionNull using (Kills)
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as Grading
import HopfInvariantOne.Geometry.CohomologyLayerComplex as Geo
import HopfInvariantOne.Geometry.BoundedFreeBarWordExtension as Word
import HopfInvariantOne.Continuation.ShiftedBarHomotopyStart as Start
import HopfInvariantOne.Continuation.ConvolutionBarHomotopyStep as Step

-- A common augmentation determines a map out of the free bar up to
-- bounded, operation-linear homotopy in any tower with the indicated ghosts.
module At (X : ℕ → Pointed₀) (i : (s : ℕ) → X (suc s) →∙ X s)
  (range : Grading.Cutoffs) (w origin : ℕ) where

  up : {k : ℕ} → w ≤ k → w ≤ suc k
  up a = ≤-trans a ≤-sucℕ
  private
    C : ℕ → Pointed₀
    C s = PointedArrow.Cofiber (i s)
    module P (r : ℕ) = Bar.In range r
    module D (s d : ℕ) = Geo.Differential (i (suc s)) (i s) ℤ/2 d
    module V (s k : ℕ) (a : w ≤ k) = Word.At range (s + origin) (suc k) w (up a) (C s)
    module H (s k : ℕ) (a : w ≤ k) = Word.At range (s + origin) k w a (C (suc s))
    module Init (k : ℕ) (a : w ≤ k) = Start.At range origin k w a (up a) (i 1) (i 0)
    module Next (s k : ℕ) (a : w ≤ k) = Step.At range (s + origin) k w a (up a) (i (2 + s)) (i (suc s)) (i s)
  Row = V.Values
  Law : (s k : ℕ) (a : w ≤ k) → Row s (suc k) (up a) → Row (suc s) k a → Type₀
  Law s k a l u = (r : ℕ) (b : r ≤ w) (z : P.free-leading r (suc (s + origin)) .fst) →
    D.differential s (2 + (k + r)) .fst (V.In.extension (suc s) k a u r b .fst z) ≡
    V.In.extension s (suc k) (up a) l r b .fst (P.differential r (s + origin) .fst z)

  Lower : (s k : ℕ) (a : w ≤ k) → Row s k a → Type₀
  Lower zero k a u = Unit
  Lower (suc s) k a u = Σ[ l ∈ Row s (suc k) (up a) ] (Law s k a l u × Lower s (suc k) (up a) l)

  Conditions : (s k : ℕ) (a : w ≤ k) (l v : Row s k a) → Lower s k a l → Lower s k a v → Type₀
  Conditions zero k a l v _ _ = ((r : ℕ) → r ≤ w → Kills (i 1) (suc (k + r))) × Init.From.Agrees k a l v
  Conditions (suc s) k a l v ll vv = ((r : ℕ) → r ≤ w → Kills (i (2 + s)) (suc (k + r))) ×
    ((r : ℕ) → r ≤ w → Kills (i s) (2 + (k + r))) ×
    Conditions s (suc k) (up a) (ll .fst) (vv .fst) (ll .snd .snd) (vv .snd .snd)

  Equations : (s k : ℕ) (a : w ≤ k) (l v : Row s k a) → Lower s k a l → Lower s k a v → H.Values s k a → Type₀
  Equations zero k a l v _ _ u = Init.From.Equation k a l v u
  Equations (suc s) k a l v ll vv u = Σ[ h ∈ H.Values s (suc k) (up a) ]
    (Next.From.Equation s k a l v h u × Equations s (suc k) (up a) (ll .fst) (vv .fst) (ll .snd .snd) (vv .snd .snd) h)

  private
    on-boundary : (s k : ℕ) (a : w ≤ k) (l v : Row s k a) (ll : Lower s k a l) (vv : Lower s k a v)
      (h : H.Values s k a) → Equations s k a l v ll vv h →
      (r : ℕ) (b : r ≤ w) (z : P.free-leading r (suc (s + origin)) .fst) → let dz = P.differential r (s + origin) .fst z in
      D.differential s (suc (k + r)) .fst (H.In.extension s k a h r b .fst dz) ≡
      AbGroupStr._+_ (V.H s k a r .snd) (V.In.extension s k a l r b .fst dz) (V.In.extension s k a v r b .fst dz)
    on-boundary zero k a l v ll vv h eq r b z = eq r b (P.differential r origin .fst z)
    on-boundary (suc s) k a l v ll vv h (prev , eq , _) r b z =
      sym (G.+IdR _) ∙ cong (G._+_ _) (sym (cong (previous .fst) (P.boundary-square r (s + origin) z) ∙ IsGroupHom.pres1 (previous .snd)))
        ∙ eq r b (P.differential r (suc (s + origin)) .fst z)
      where
      module G = AbGroupStr (V.H (suc s) k a r .snd)
      previous = H.In.extension s (suc k) (up a) prev r b

  homotopy : (s k : ℕ) (a : w ≤ k) (l v : Row s k a) (ll : Lower s k a l) (vv : Lower s k a v) →
    Conditions s k a l v ll vv → PT.∥ Σ[ h ∈ H.Values s k a ] Equations s k a l v ll vv h ∥₁
  homotopy zero k a l v ll vv (ghost , augment) = Init.From.choose k a l v ghost augment
  homotopy (suc s) k a l v ll vv (first , last , cond) =
    PT.rec PT.squash₁ continue (homotopy s (suc k) (up a) (ll .fst) (vv .fst) (ll .snd .snd) (vv .snd .snd) cond)
    where
    module S = Next s k a
    module LL = V.In s (suc k) (up a) (ll .fst)
    module RR = V.In s (suc k) (up a) (vv .fst)
    continue : _ → PT.∥ Σ[ h ∈ H.Values (suc s) k a ] Equations (suc s) k a l v ll vv h ∥₁
    continue (prev , eq) = PT.map (λ { (h , e) → h , prev , e , eq })
      (F.choose first last (E.closed (ll .snd .fst) (vv .snd .fst)
        (on-boundary s (suc k) (up a) (ll .fst) (vv .fst) (ll .snd .snd) (vv .snd .snd) prev eq)))
      where
      module F = S.From l v prev
      module E = F.Previous LL.extension RR.extension
