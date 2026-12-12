{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=120 #-}
module StableFiveLift where

-- A geometric sufficient condition at five. The target is the seventh
-- loop space of the suspension of the actual octonionic plane.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _·_)
open import Cubical.Data.Nat.Mod using (_mod_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Empty using (isProp⊥)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Susp using (Susp∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω^_; Ω→pres∙)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemSeven.Client using (K)
open import BS3OctonionicProjection using (Plane; projection; line)
open import BS3OctonionicExtension using (Extension)
open import BS3Seventh using (σ; extension-criterion)
open import HigherLoopFive using (module CP; incl; divides; Bottom) renaming (line to complex-line)
open import HigherLoopSuspension using (iterate)
open import HigherLoopTarget using (B)
import LineCalibration as L
import CancelFortyEight

private
  module V = L.On.Via projection Plane line
  module H = GroupStr (snd K)
  abstract
    commute : {A D : Pointed₀} (f : A →∙ D) (n : ℕ) (x : typ (Ω A)) →
      fst (Ω→ f) (iterate A n x) ≡ iterate D n (fst (Ω→ f) x)
    commute f zero x = snd (Ω→ f)
    commute {A} f (suc n) x =
      Ω→pres∙ f x (iterate A n x) ∙ cong (fst (Ω→ f) x ∙_) (commute f n x)

Target = (Ω^ 7) (Susp∙ (typ Plane))
entry = V.entry

LineLift : ℕ → Type₀
LineLift n = Σ[ g ∈ (CP.HP 5 → typ Target) ]
  ((x : CP.HP 1) → g (incl x) ≡ iterate V.loops n (entry (fst complex-line x)))

module With (k : ℕ) (e : Extension k) where
  private module E = V.Extend k (fst e) (snd e)

  project : (n : ℕ) → LineLift n → CP.HP 5 → typ (Ω B)
  project n h x = fst (Ω→ E.project) (fst h x)

  abstract
    restriction : (n : ℕ) (h : LineLift n) → Bottom (n · k) (project n h)
    restriction n h x =
      cong (fst (Ω→ E.project)) (snd h x)
      ∙ commute E.project n (entry (fst complex-line x))
      ∙ cong (iterate B n) (E.value (fst complex-line x))
      ∙ L.scale n k (L.unit (fst complex-line x))

    constraint : (n : ℕ) → LineLift n → (n · k) mod 5 ≡ 0
    constraint n h = divides (n · k) (project n h) (restriction n h)

abstract
  detects : (n : ℕ) → ¬ n mod 5 ≡ 0 → LineLift n → ¬ pos 48 ℤ[ K ]· σ ≡ H.1g
  detects n unit h z = T.rec isProp⊥
    (λ e → unit (CancelFortyEight.cancel n (With.constraint 48 e n h)))
    (fst (extension-criterion 48) z)
