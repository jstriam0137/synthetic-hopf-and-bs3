{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module RimRetraction where

-- The two adjunction counits recover the suspended bottom class
-- after collapsing the first (seven-dimensional) rim of J₂(S⁴).
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_; idfun)
open import Cubical.Foundations.Equiv using (secEq; invEq)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; zero; suc; +-comm)
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Susp using
  (north; south; merid; Susp; suspFun; suspFunComp; suspFunIdFun; toSusp; ΩSuspAdjointIso)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedSubtr; isConnectedPath)
open import StemSeven.NineRunExcision using (up; compose)
open import StemSeven.JamesReading using (module M)
open import SuspendedClasses using (normalize)
import RimSphere as R
private
  module D where
    d : S₊ 3 → typ R.W
    d = fst (Ω→ M.bottom) ∘ toSusp (S₊∙ 3)
    Marked : (S₊∙ 10 →∙ R.Q) → Type₀
    Marked g = suspFun (fst g) ≡ invEq R.quotient ∘ up 8 d

private
  module A = M.J₂.LoopComparison 4 (sphereConnected 4) (isConnectedSubtr 2 3
    (subst (λ k → isConnected k (S₊ 4)) (+-comm 2 3) (sphereConnected 4)))

  ev : Susp (typ R.W) → typ M.stage
  ev north = pt M.stage
  ev south = pt M.stage
  ev (merid w i) = w i

  read : Susp (typ M.stage) → S₊ 5
  read north = north
  read south = north
  read (merid m i) = fst M.read m i

  abstract
    bottom : ev ∘ suspFun D.d ≡ fst M.bottom
    bottom = funExt (λ { north → refl ; south → refl ; (merid x i) → refl })
      ∙ cong fst (Iso.sec (ΩSuspAdjointIso {A = S₊∙ 3} {B = M.stage}) M.bottom)

    identity : read ∘ suspFun (fst M.bottom) ≡ idfun _
    identity = funExt (λ { north → refl ; south → refl ; (merid x i) → λ k →
      A.bottom-is-suspension-unit x k i }) ∙ sym (cong fst (normalize 3 (idfun∙ _))) ∙ suspFunIdFun

    double : (read ∘ suspFun ev) ∘ up 2 D.d ≡ idfun _
    double = cong (read ∘_) (sym (suspFunComp ev (suspFun D.d)) ∙ cong suspFun bottom) ∙ identity

    unit : (k : ℕ) {X : Type₀} → up k (idfun X) ≡ idfun _
    unit zero = refl
    unit (suc k) = cong suspFun (unit k) ∙ suspFunIdFun

fold : Susp (typ R.Q) → S₊ 11
fold = up 6 (read ∘ suspFun ev) ∘ fst R.quotient

abstract
  marked : (g : S₊∙ 10 →∙ R.Q) → D.Marked g → fold ∘ suspFun (fst g) ≡ idfun _
  marked g h = cong (up 6 (read ∘ suspFun ev) ∘_) (cong (fst R.quotient ∘_) h
    ∙ funExt (λ x → secEq R.quotient (up 8 D.d x)))
    ∙ sym (compose 6 (read ∘ suspFun ev) (up 2 D.d)) ∙ cong (up 6) double ∙ unit 6

  choose : T.∥ fold north ≡ north ∥₁
  choose = Tr.rec T.squash₁ T.∣_∣₁ (fst
    (isConnectedPath 1 (isConnectedSubtr 2 10 (sphereConnected 11)) (fold north) north))
