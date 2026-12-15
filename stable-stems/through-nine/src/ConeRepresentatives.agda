{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ConeRepresentatives where

-- A common representative in Cη₆. Four suspensions yield the marked
-- lift V in Cη₁₀. Seven yield the negative of the coextension in Cη₁₃.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected; invSphere'; invSphere'≡)
open import Cubical.HITs.Susp using (north; south; merid; invSusp)
open import Cubical.HITs.Pushout.Base using (cofib∙; inl; inr; push)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; -Π)
open import Cubical.Homotopy.HopfInvariant.HopfMap using (HopfMap)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; IsGroupHom; isMono; isInjective)
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow; connecting∙)
open import StableStems.Vanishing using (fourth-stem; fifth-stem)
open import StemSeven.CellCollapse using (collapse)
open import StemSeven.CircleExponents using (Exponent)
import StemSeven.LowExcision as Excision
open import HopfProducts using (module Suspensions)
import CayleyDicksonPointedProjection as Hopf
import Toda
import NuBar
import ConeMarked as M
import EighthStem
import ConeSuspension
open import SuspendedClasses using (S; up∙; pointed; compose)

private
  module N = Suspensions 3 Hopf.projection-pointed
  module T = NuBar.T
  module V = EighthStem.Cone

η₆ : S₊∙ 7 →∙ S₊∙ 6
η₆ = Suspensions.marked 1 HopfMap 3

ν₈ : S₊∙ 11 →∙ S₊∙ 8
ν₈ = N.marked 3

module C = ConeSuspension.At η₆
B = PointedArrow.Cofiber η₆

i : S₊∙ 6 →∙ B
i = PointedArrow.quotient η₆

q : B →∙ S₊∙ 8
q = connecting∙ (fst η₆)

e₄ : S 4 B →∙ M.Cη₁₀
e₄ = ≃∙map (C.equiv 4)

e₇ : S 7 B →∙ T.C
e₇ = ≃∙map (C.equiv 7)

Lifts : Type₀
Lifts = Σ[ v ∈ (S₊∙ 11 →∙ B) ] q ∘∙ v ≡ ν₈

private
  module Start = Toda.Triple (idfun∙ (S₊∙ 6)) η₆ (N.marked 2)
  abstract
    agrees : {X Y : Type₀} (f : X → Y) → connecting∙ f ≡ (collapse , refl)
    agrees f = ΣPathP (funExt same , refl)
      where
      same : (x : typ (cofib∙ f)) → fst (connecting∙ f) x ≡ collapse x
      same (inl tt) = refl
      same (inr _) = refl
      same (push _ t) = refl

    coextend : Start.Right → Lifts
    coextend p = Start.coextension p ,
      cong (_∘∙ Start.coextension p) (agrees (fst η₆)) ∙ Start.lift p

abstract
  lifts : PT.∥ Lifts ∥₁
  lifts = PT.map coextend
    (Iso.fun ST.PathIdTrunc₀Iso (isContr→isProp (fourth-stem 0) _ _))

abstract
  ν₁₀-agrees : up∙ 2 ν₈ ≡ NuBar.ν₁₀
  ν₁₀-agrees = cong (up∙ 2) (sym (N.agrees 3)) ∙ N.agrees 5

  ν₁₅-agrees : up∙ 7 ν₈ ≡ M.ν₁₅
  ν₁₅-agrees = cong (up∙ 7) (sym (N.agrees 3)) ∙ N.agrees 10

  ν₁₇-agrees : up∙ 9 ν₈ ≡ N.marked 12
  ν₁₇-agrees = cong (up∙ 9) (sym (N.agrees 3)) ∙ N.agrees 12

private
  abstract
    four : up∙ 4 ν₈ ≡ M.ν₁₂
    four = cong (up∙ 4) (sym (N.agrees 3)) ∙ N.agrees 7

    -- A reflection of the target of an ordinary suspension is inverse
    -- in the group of pointed homotopy classes.
    reflect : (f : S₊∙ 17 →∙ S₊∙ 14) →
      invSusp ∘ fst (up∙ 1 f) ≡ fst (-Π (up∙ 1 f))
    reflect f = natural ∙ cong (fst g ∘_) (sym (funExt (invSphere'≡ {n = 18})))
      ∙ sym inverse
      where
      g : S₊∙ 18 →∙ S₊∙ 15
      g = up∙ 1 f
      natural : invSusp ∘ fst g ≡ fst g ∘ invSusp
      natural = funExt λ { north → refl ; south → refl ; (merid a t) → refl }
      inverse : fst (-Π g) ≡ fst g ∘ invSphere'
      inverse = funExt λ { north → refl ; south → refl ; (merid a t) → refl }

  -- The kernel on π₁₈ comes from π₁₈(S¹³), which is zero.
  trivial : Exponent 1 (π'Gr 17 (S₊∙ 13))
  trivial x = isContr→isProp (fifth-stem 6) _ _

  module E = Excision.On 13 12 (S₊∙ 13) (fst NuBar.η₁₃) (sphereConnected 13)
  module K = E.At 17 1 (8 , refl) trivial
  module G = GroupStr (snd K.G)
  module H = GroupStr (snd K.H)
  module D = GroupStr (snd (π'Gr 17 (S₊∙ 10)))

  abstract
    mono : isMono (π'∘∙Hom 17 T.projection)
    mono = isInjective→isMono K.send kernel
      where
      kernel : isInjective K.send
      kernel x p = sym (G.·IdR x) ∙ K.kernel x p

    opposite : D.inv NuBar.ν̄ ≡ NuBar.ν̄
    opposite = GroupTheory.·CancelL (π'Gr 17 (S₊∙ 10)) NuBar.ν̄
      (D.·InvR NuBar.ν̄ ∙ sym NuBar.twice ∙ cong (NuBar.ν̄ D.·_) (D.·IdR NuBar.ν̄))

module At (v : S₊∙ 11 →∙ B) (p : q ∘∙ v ≡ ν₈) where
  private
    u = e₄ ∘∙ up∙ 4 v
    w = e₇ ∘∙ up∙ 7 v

    abstract
      lifted : (k : ℕ) → fst (up∙ k q ∘∙ up∙ k v) ≡ fst (up∙ k ν₈)
      lifted k = cong fst (sym (compose k q v) ∙ cong (up∙ k) p)

      lift₁₂ : ∣ M.q ∘∙ u ∣₂ ≡ ∣ M.ν₁₂ ∣₂
      lift₁₂ = pointed (isConnectedSubtr 3 10 (sphereConnected 12)) (M.q ∘∙ u) M.ν₁₂
        (funExt (λ x → C.top 4 (fst (up∙ 4 v) x)) ∙ lifted 4 ∙ cong fst four)

      lift₁₅ : ∣ T.projection ∘∙ w ∣₂ ≡ H.inv ∣ M.ν₁₅ ∣₂
      lift₁₅ = pointed (isConnectedSubtr 3 13 (sphereConnected 15))
        (T.projection ∘∙ w) (-Π M.ν₁₅)
        (cong (λ h → fst h ∘ fst w) (sym (agrees (fst NuBar.η₁₃)))
          ∙ funExt (λ x → C.top 7 (fst (up∙ 7 v) x))
          ∙ cong (invSusp ∘_) (lifted 7)
          ∙ reflect (up∙ 6 ν₈)
          ∙ cong (λ h → fst (-Π h)) ν₁₅-agrees)

      negative : (s : T.Right) → ∣ w ∣₂ ≡ G.inv ∣ T.coextension s ∣₂
      negative s = mono {∣ w ∣₂} {G.inv ∣ T.coextension s ∣₂}
        (lift₁₅ ∙ cong H.inv (sym (cong ∣_∣₂ (T.lift s)))
          ∙ sym (IsGroupHom.presinv (snd K.send) ∣ T.coextension s ∣₂))

      value : (r : T.Left) (s : T.Right) → ∣ T.extension r ∘∙ w ∣₂ ≡ NuBar.ν̄
      value r s = cong (fst post) (negative s)
        ∙ IsGroupHom.presinv (snd post) ∣ T.coextension s ∣₂
        ∙ cong D.inv (sym (NuBar.computes r s)) ∙ opposite
        where
        post : GroupHom K.G (π'Gr 17 (S₊∙ 10))
        post = π'∘∙Hom 17 (T.extension r)

  abstract
    low : ∣ e₄ ∘∙ up∙ 4 v ∣₂ ≡ V.V
    low = PT.rec (ST.squash₂ _ _) (λ t → sym (V.computes u t))
      (Iso.fun ST.PathIdTrunc₀Iso lift₁₂)

    bracket : (r : T.Left) → ∣ T.extension r ∘∙ (e₇ ∘∙ up∙ 7 v) ∣₂ ≡ NuBar.ν̄
    bracket r = PT.rec (ST.squash₂ _ _) (λ z → value r (snd z)) NuBar.B.choices
