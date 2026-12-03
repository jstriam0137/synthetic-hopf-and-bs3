{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.ReaderPinnedIteration where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Equiv using (idEquiv; isEquiv)
open import Cubical.Foundations.GroupoidLaws using (cong-∙)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Data.Sigma using (Σ-syntax)
open import Cubical.HITs.Pushout.Base using (cofib∙)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω→∘∙; Ω^_; Ω^→; Ω≃∙)
import Cubical.Homotopy.Group.LES as LES
import HopfInvariantOne.Geometry.EMHomotopyEvaluation as EM
import HopfInvariantOne.Geometry.IteratedConeRelativeScore as Score
import HopfInvariantOne.Geometry.IteratedCofiberCounit as L
import HopfInvariantOne.Geometry.LoopedCofiberComparisonMap as M
import HopfInvariantOne.Geometry.RelativeLoopShift as Fiber
import HopfInvariantOne.Geometry.RelativeCofiberFiberClass as F

private
  Arrow = Σ[ A ∈ Pointed₀ ] Σ[ B ∈ Pointed₀ ] A →∙ B
  fib : Arrow → Pointed₀
  fib (A , B , f) = fiber∙ f
  cof : Arrow → Pointed₀
  cof (A , B , f) = cofib∙ (f .fst)
  loop = M.Alignment.Step

  -- The same path identifying the two loop recursions carries the arrow,
  -- its coefficient and the entire relative representative simultaneously.
  Datum = Σ[ a ∈ Arrow ] Σ[ P ∈ Pointed₀ ] (fib a →∙ Ω P)
  next : Datum → Datum
  next ((A , B , f) , P , u) = (Ω A , Ω B , Ω→ f) , Ω P , Score.Step.shift f u

private
  -- Inner and outer below are written componentwise. This keeps the types
  -- of both endpoints definitionally identical to the public counit API.
  innerA = M.Alignment.inside
  outerA = M.Alignment.outside
  moveA = M.Alignment.commute
  sameA = M.Alignment.compare

  out : (r : ℕ) (a : Arrow) (P : Pointed₀) → (fib a →∙ Ω P) → fib (outerA r a) →∙ Ω ((Ω^ r) P)
  out zero a P u = u
  out (suc r) a P u = Score.Step.shift (outerA r a .snd .snd) (out r a P u)

  innerD outerD : ℕ → Datum → Datum
  innerD r (a , P , u) = innerA r a , L.loopObject r P , Score.shift r (a .snd .snd) u
  outerD r (a , P , u) = outerA r a , (Ω^ r) P , out r a P u
  moveD : (r : ℕ) (d : Datum) → innerD r (next d) ≡ next (innerD r d)
  moveD zero d = refl
  moveD (suc r) d = moveD r (next d)
  sameD : (r : ℕ) (d : Datum) → innerD r d ≡ outerD r d
  sameD zero d = refl
  sameD (suc r) d = moveD r d ∙ cong next (sameD r d)
  project-move : (r : ℕ) (d : Datum) → cong fst (moveD r d) ≡ moveA r (d .fst)
  project-move zero d = refl
  project-move (suc r) d = project-move r (next d)
  project : (r : ℕ) (d : Datum) → cong fst (sameD r d) ≡ sameA r (d .fst)
  project zero d = refl
  project (suc r) d = cong-∙ fst (moveD r d) (cong next (sameD r d))
    ∙ cong₂ _∙_ (project-move r d) (cong (cong loop) (project r d))

  back : {ℓ : Level} {D : Type ℓ} (X : D → Pointed₀) {a b : D} (p : a ≡ b) → X b →∙ X a
  back X {a} p = subst (λ Z → Z →∙ X a) (cong X p) (idfun∙ _)
  back-equiv : {ℓ : Level} {D : Type ℓ} (X : D → Pointed₀) {a b : D} (p : a ≡ b) →
    isEquiv (back X p .fst)
  back-equiv X {a} = J (λ b p → isEquiv (back X p .fst))
    (subst (λ m → isEquiv (m .fst)) (sym (transportRefl (idfun∙ (X a)))) (idEquiv _ .snd))
  obs-back : {a b : Arrow} (p : a ≡ b) (n : ℕ) (v : cof a →∙ EM∙ ℤ/2 (3 + n)) →
    F.At.obs (b .snd .snd) n (v ∘∙ back cof p) ≡ F.At.obs (a .snd .snd) n v ∘∙ back fib p
  obs-back {a} = J (λ b p → (n : ℕ) (v : cof a →∙ EM∙ ℤ/2 (3 + n)) →
    F.At.obs (b .snd .snd) n (v ∘∙ back cof p) ≡ F.At.obs (a .snd .snd) n v ∘∙ back fib p)
    (λ n v → cong (F.At.obs (a .snd .snd) n) (cong (v ∘∙_) (transportRefl (idfun∙ _)) ∙ ∘∙-idˡ v)
      ∙ sym (∘∙-idˡ (F.At.obs (a .snd .snd) n v))
      ∙ cong (F.At.obs (a .snd .snd) n v ∘∙_) (sym (transportRefl (idfun∙ _))))
  coeff : Datum → Pointed₀
  coeff d = Ω (d .snd .fst)
  value : (d : Datum) → fib (d .fst) →∙ coeff d
  value d = d .snd .snd
  back-path : {d e : Datum} (p : d ≡ e) →
    value d ∘∙ back fib (cong fst p) ≡ back coeff p ∘∙ value e
  back-path {d} = J (λ e p → value d ∘∙ back fib (cong fst p) ≡ back coeff p ∘∙ value e)
    (cong (value d ∘∙_) (transportRefl (idfun∙ _)) ∙ ∘∙-idˡ (value d)
     ∙ sym (∘∙-idʳ (value d)) ∙ cong (_∘∙ value d) (sym (transportRefl (idfun∙ _))))

  pinned = Fiber.fiber-loop-equivalence
  bare : {A B : Pointed₀} (f : A →∙ B) → fiber∙ (Ω→ f) →∙ Ω (fiber∙ f)
  bare f = Iso.inv (LES.ΩFibreIso f) , LES.ΩFibreIso⁻∙ f
  one : {A B : Pointed₀} (f : A →∙ B) → ≃∙map (pinned 1 f) ≡ bare f
  one f = cong (_∘∙ bare f) (EM.loop-identity (fiber∙ f)) ∙ ∘∙-idʳ (bare f)

reorder : (r : ℕ) (P : Pointed₀) → (Ω^ r) (Ω P) ≃∙ Ω ((Ω^ r) P)
reorder zero P = idEquiv∙ _
reorder (suc r) P = Ω≃∙ (reorder r P)

private
  outer-read : (r : ℕ) (a : Arrow) (P : Pointed₀) (u : fib a →∙ Ω P) →
    out r a P u ≡ ≃∙map (reorder r P) ∘∙ (Ω^→ r u ∘∙ ≃∙map (pinned r (a .snd .snd)))
  outer-read zero a P u = sym (∘∙-idˡ u) ∙ sym (∘∙-idʳ _)
  outer-read (suc r) a P u = cong₂ _∘∙_ (cong Ω→ (outer-read r a P u)) (one fᵣ)
    ∙ cong (_∘∙ b) (Ω→∘∙ m (v ∘∙ w)) ∙ ∘∙-assoc (Ω→ m) (Ω→ (v ∘∙ w)) b
    ∙ cong (Ω→ m ∘∙_) (cong (_∘∙ b) (Ω→∘∙ v w) ∙ ∘∙-assoc (Ω→ v) (Ω→ w) b)
    where
    fᵣ = outerA r a .snd .snd
    b = bare fᵣ
    m = ≃∙map (reorder r P)
    v = Ω^→ r u
    w = ≃∙map (pinned r (a .snd .snd))

module At {A B P : Pointed₀} (r : ℕ) (f : A →∙ B) (u : fiber∙ f →∙ Ω P) where
  private
    datum : Datum
    datum = (A , B , f) , P , u
    path = sameD r datum
  fiber-back = back fib (sameA r (A , B , f))
  coefficient-back = back coeff path
  coefficient-equiv : Ω ((Ω^ r) P) ≃∙ Ω (L.loopObject r P)
  coefficient-equiv = (coefficient-back .fst , back-equiv coeff path) , coefficient-back .snd
  abstract
    observation : (n : ℕ) (v : cof (innerA r (A , B , f)) →∙ EM∙ ℤ/2 (3 + n)) →
      F.At.obs (Ω^→ r f) n (v ∘∙ M.Target.back f r) ≡ F.At.obs (L.loopArrow r f) n v ∘∙ fiber-back
    observation = obs-back (sameA r (A , B , f))
    read : Score.shift r f u ∘∙ fiber-back ≡
      coefficient-back ∘∙ (≃∙map (reorder r P) ∘∙ (Ω^→ r u ∘∙ ≃∙map (pinned r f)))
    read = cong (Score.shift r f u ∘∙_) (cong (back fib) (sym (project r datum)))
      ∙ back-path path ∙ cong (coefficient-back ∘∙_) (outer-read r (A , B , f) P u)
