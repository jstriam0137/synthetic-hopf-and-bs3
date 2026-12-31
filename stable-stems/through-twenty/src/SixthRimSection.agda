{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixthRimSection where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_; idfun)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Truncation as Tr

private module JamesRimCounit where
  -- The two adjunction counits recover the suspended bottom class
  -- after collapsing the first rim of J₂(Sᵈ).
  open import Cubical.Foundations.Equiv using (secEq; invEq)
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Data.Nat using (ℕ; zero; suc; +-comm)
  open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
  open import Cubical.HITs.Susp using (north; south; merid; Susp; Susp∙; Susp^'; suspFun; suspFunComp;
    suspFunIdFun; toSusp; ΩSuspAdjointIso)
  open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
  open import Cubical.Homotopy.Connected using (isConnected; isConnectedSubtr; isConnectedPath)
  open import StemSeven.NineRunExcision using (up; compose)
  open import SuspendedClasses using (normalize)
  import StemSeven.JamesStage as Stage

  module At (r : ℕ) where
    module M = Stage.At r using (module J₂; X; bottom; d; read; stage)
    W = Ω M.stage
    d : S₊ (suc r) → typ W
    d = fst (Ω→ M.bottom) ∘ toSusp (S₊∙ (suc r))
    module A = M.J₂.LoopComparison M.d (sphereConnected M.d)
      (isConnectedSubtr 2 (suc r) (subst (λ k → isConnected k (fst M.X))
         (+-comm 2 (suc r)) (sphereConnected M.d)))

    ev : Susp (typ W) → typ M.stage
    ev north = pt M.stage
    ev south = pt M.stage
    ev (merid w i) = w i

    read : Susp (typ M.stage) → S₊ (suc M.d)
    read north = north
    read south = north
    read (merid m i) = fst M.read m i

    abstract
      bottom : ev ∘ suspFun d ≡ fst M.bottom
      bottom = funExt (λ { north → refl ; south → refl ; (merid x i) → refl })
        ∙ cong fst (Iso.sec (ΩSuspAdjointIso {A = S₊∙ (suc r)} {B = M.stage}) M.bottom)

      identity : read ∘ suspFun (fst M.bottom) ≡ idfun _
      identity = funExt (λ { north → refl ; south → refl ; (merid x i) → λ k →
        A.bottom-is-suspension-unit x k i }) ∙ sym (cong fst (normalize (suc r) (idfun∙ _))) ∙ suspFunIdFun

      double : (read ∘ suspFun ev) ∘ up 2 d ≡ idfun _
      double = cong (read ∘_) (sym (suspFunComp ev (suspFun d)) ∙ cong suspFun bottom) ∙ identity

      unit : (k : ℕ) {X : Type₀} → up k (idfun X) ≡ idfun _
      unit zero = refl
      unit (suc k) = cong suspFun (unit k) ∙ suspFunIdFun

    fold : (n : ℕ) → Susp^' n (Susp (Susp (typ W))) → Susp^' n (S₊ (suc M.d))
    fold = λ n → up n (read ∘ suspFun ev)
    section : (n : ℕ) → Susp^' n (S₊ (suc M.d)) → Susp^' n (Susp (Susp (typ W)))
    section = λ n → up n (up 2 d)

    abstract
      retract : (n : ℕ) → fold n ∘ section n ≡ idfun _
      retract n = sym (compose n (read ∘ suspFun ev) (up 2 d)) ∙ cong (up n) double ∙ unit n

open import Cubical.Foundations.Equiv using (_≃_; idEquiv; invEquiv; compEquiv; invEq; secEq)
open import Cubical.Foundations.GroupoidLaws using (cong-∙; rUnit)
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv; isoToIsEquiv)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom)
import JamesPair

-- Collapse the eleven-dimensional rim. The degree-16 generator
-- of the quotient has a suspended retraction onto S¹⁷.
open import Cubical.HITs.Susp using (Susp^'; Susp∙; toSusp; north; merid; suspFun)
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
open import SuspendedClasses using (step; normalize)
open import StemSeven.NineRunExcision using (up; c-up; cf-up)
open import Cubical.HITs.Susp using (Susp)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isSurjective; isInIm; isInjective)
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ-gen-by-idfun)
open import HopfKernel.AttachmentKernel using (post-surjective)
open import SixthRimBase using (module M; W; d; connected)
import Cubical.Data.Int.Base
open import CyclicProjectionKernel using (Cyclic)
import FibreConeExcision

import JamesRimQuotient
open IsGroupHom

module R = JamesRimQuotient.At 4
module B = JamesRimCounit.At 4
F = M.Q.fib
private
  module E = JamesPair.Quotient 14 11 5 refl (sphereConnected 11) M.rim
    (isConnectedFunSubtr 6 10 _ M.rim-connected)
module L = FibreConeExcision.Attachment 15 11 6 refl (sphereConnected 11) M.rim
  (isConnectedFunSubtr 7 9 _ M.rim-connected)
j = E.j
q = π'∘∙Hom 15 j
p = M.Q.fib→A 15
H = π'Gr 15 F
Marked : (S₊∙ 16 →∙ R.Q) → Type₀
Marked g = suspFun (fst g) ≡ invEq R.quotient ∘ B.section 10

fold : Susp (typ R.Q) → S₊ 17
fold = B.fold 10 ∘ fst R.quotient

private
  Y = Susp∙ (Susp^' 11 (typ W))
  pushed : S₊∙ 17 →∙ Y
  pushed = B.section 10 , refl

  abstract
    raised : isConnectedFun 22 (fst pushed)
    raised = cf-up 12 10 _ connected

    lower-axis : (g : S₊∙ 16 →∙ R.Q) →
      isConnectedFun 22 (suspFun (fst g)) → isConnectedFun 21 (fst g)
    lower-axis g h = isConnectedFunCancel' (fst g) (toSusp R.Q) 21
      (isConnectedFunSubtr 22 10 _ (isConnectedσ 15 {A = R.Q} R.connected))
      (subst (isConnectedFun 21) natural
        (isConnectedComp (cong (suspFun (fst g))) (toSusp (S₊∙ 16)) 21
          (isConnectedCong 21 _ h)
          (isConnectedFunSubtr 21 11 _ (isConnectedσ 15 {A = S₊∙ 16} (sphereConnected 16)))))
      where
      natural : cong (suspFun (fst g)) ∘ toSusp (S₊∙ 16) ≡ toSusp R.Q ∘ fst g
      natural = funExt λ x → cong-∙ (suspFun (fst g)) (merid x) (sym (merid (ptSn 16)))
        ∙ cong (merid (fst g x) ∙_) (cong (λ y → sym (merid y)) (snd g))

    desuspend : (z : S₊∙ 17 →∙ Susp∙ (typ R.Q)) →
      T.∥ Σ[ g ∈ (S₊∙ 16 →∙ R.Q) ] suspFun (fst g) ≡ fst z ∥₁
    desuspend z = choose (invEq e ST.∣ z ∣₂) (secEq e _)
      where
      e : π' 16 R.Q ≃ π' 17 (Susp∙ (typ R.Q))
      e = fst (step R.Q 15 15 R.connected (14 , refl))
      choose : (a : π' 16 R.Q) → fst e a ≡ ST.∣ z ∣₂ →
        T.∥ Σ[ g ∈ (S₊∙ 16 →∙ R.Q) ] suspFun (fst g) ≡ fst z ∥₁
      choose = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → T.squash₁)) λ g p →
        T.map (λ q → g , cong fst q)
          (Iso.fun ST.PathIdTrunc₀Iso (cong ST.∣_∣₂ (normalize 15 g) ∙ p))

    generator : T.∥ Σ[ g ∈ (S₊∙ 16 →∙ R.Q) ] Marked g ∥₁
    generator = Tr.rec T.squash₁ (λ p → desuspend (invEq R.quotient ∘ fst pushed , p))
      (fst (isConnectedPath 1 (isConnectedSubtr 2 16 (isConnectedSusp 17 R.connected))
        (invEq R.quotient north) north))

module Given (low : isContr (π' 15 (S₊∙ 11))) (high : isContr (π' 16 (S₊∙ 11))) where
  abstract
    onto : isSurjective q
    onto = E.surjects (λ _ _ → isContr→isProp low _ _)

    mono : isInjective q
    mono x k = T.rec (ST.squash₂ _ _) (λ { (v , t) → sym t
      ∙ cong (fst (π'∘∙Hom 15 M.rim)) (isContr→isProp high _ _)
      ∙ pres1 (snd (π'∘∙Hom 15 M.rim)) }) (L.kernel x k)
    marked : T.∥ Σ[ v ∈ (S₊∙ 16 →∙ F) ] Marked (E.j ∘∙ v) ∥₁
    marked = T.rec T.squash₁ (λ { (g , h) → T.rec T.squash₁ (λ { (u , e) → choose g h u e })
      (onto ST.∣ g ∣₂) }) generator
      where
      choose : (g : S₊∙ 16 →∙ R.Q) → Marked g → (u : π' 16 F) →
        fst (π'∘∙Hom 15 E.j) u ≡ ST.∣ g ∣₂ →
        T.∥ Σ[ v ∈ (S₊∙ 16 →∙ F) ] Marked (E.j ∘∙ v) ∥₁
      choose g h = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → T.squash₁)) λ v e →
        T.map (λ p → v , cong (λ z → suspFun (fst z)) p ∙ h)
          (Iso.fun (ST.PathIdTrunc₀Iso {a = E.j ∘∙ v} {b = g}) e)

    accurate : (g : S₊∙ 16 →∙ R.Q) → Marked g → isConnectedFun 21 (fst g)
    accurate g p = lower-axis g (subst (isConnectedFun 22) (sym p)
      (isConnectedComp _ _ 22 (isEquiv→isConnected _ (snd (invEquiv R.quotient)) 22) raised))

    cyclic : Cyclic H
    cyclic = T.map (λ { (v , t) → ST.∣ v ∣₂ , generator-of v t }) marked
      where
      generator-of : (v : S₊∙ 16 →∙ F) → Marked (j ∘∙ v) → (x : fst H) →
        T.∥ Σ[ n ∈ Cubical.Data.Int.Base.ℤ ] x ≡ n ℤ[ H ]· ST.∣ v ∣₂ ∥₁
      generator-of v t x = T.map (λ { (a , r) → let n , b = πₙ'Sⁿ-gen-by-idfun 15 a in
        n , isInjective→isMono q mono {x} {n ℤ[ H ]· ST.∣ v ∣₂} (sym r ∙ cong (fst g) b
          ∙ homPresℤ· g ST.∣ idfun∙ _ ∣₂ n ∙ cong (n ℤ[ π'Gr 15 R.Q ]·_) (cong ST.∣_∣₂ (∘∙-idˡ (j ∘∙ v)))
          ∙ sym (homPresℤ· q ST.∣ v ∣₂ n)) })
        (post-surjective 15 (j ∘∙ v) (isConnectedFunSubtr 17 4 _ (accurate (j ∘∙ v) t)) (fst q x))
        where
        g : Cubical.Algebra.Group.Morphisms.GroupHom (π'Gr 15 (S₊∙ 16)) (π'Gr 15 R.Q)
        g = π'∘∙Hom 15 (j ∘∙ v)

    section : (v : S₊∙ 16 →∙ F) → Marked (j ∘∙ v) → fold ∘ suspFun (fst (j ∘∙ v)) ≡ idfun _
    section v h = cong (B.fold 10 ∘_) (cong (fst R.quotient ∘_) h
      ∙ funExt (λ x → secEq R.quotient (B.section 10 x))) ∙ B.retract 10
