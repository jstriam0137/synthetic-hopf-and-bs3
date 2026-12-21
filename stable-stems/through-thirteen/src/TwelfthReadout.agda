{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwelfthReadout where

-- Four times every class on S³ reads from the fivefold suspended
-- quotient model after four more suspensions.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
open import Cubical.HITs.Susp using (Susp; north; south; merid; suspFun)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Pushout as P
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
open import Cubical.Homotopy.Group.SuspensionMap using (botᵣ)
open import Cubical.Algebra.Group.Morphisms using (isInKer)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.NineRunExcision using (up; compose)
open import StemSeven.CircleExponents using (Exponent)
open import StemSeven.ProjectiveExtension using (L; power; module Sphere)
open import StemSeven.SphereAction using (scale; module Read)
open import SuspensionComposition using (iterate; module Along)
open import SevenIncidence using (Long; stages)
open import TwelfthCellTest using (Clear; Cancel)
import LongMooreStages
import CircleReach
import SuspendedClasses
import TwelfthCircle
open import TwelfthCellPairs using (S)

G = π'Gr 14 (S₊∙ 3)
E = iterate 14 2 4

private
  eval : Susp L → S₊ 3
  eval north = north
  eval south = north
  eval (merid u i) = u i

  abstract
    unbased : (v : S₊ 14 → L) → Sphere.value 13 v ≡ ST.∣ (eval ∘ suspFun v , refl) ∣₂
    unbased v = Tr.rec (ST.squash₂ _ _) (λ p →
      Read.pointed 13 (v , p) ∙ SuspendedClasses.pointed (isConnectedSubtr 3 1 (sphereConnected 3))
        (botᵣ {A = S₊∙ 2} 14 (v , p)) (eval ∘ suspFun v , refl)
        (funExt λ { north → refl ; south → refl ; (merid x i) → refl }))
      (fst (isConnectedPath 1 (isConnectedSubtr 2 1 (isConnectedPath 3 (sphereConnected 3) _ _))
        (v (ptSn 14)) refl))

  -- Only reachability and a factorization of the fourth power are
  -- needed. Keep this transfer independent of the skeletal model.
  module Via {X Y : Type₀} (project : X → L)
      (reach : (x : fst G) → T.∥ Σ[ v ∈ (S₊ 14 → X) ] Sphere.value 13 (project ∘ v) ≡ x ∥₁)
      (j : X → Y) (h : Y → L) (p : power 4 ∘ project ≡ h ∘ j) where
    f : (S Y) →∙ S₊∙ 7
    f = up 4 (eval ∘ suspFun h) , refl
    send = π'∘∙Hom 18 f

    abstract
      check : (v : S₊ 14 → Y) →
        fst send ST.∣ (up 5 v , refl) ∣₂ ≡ fst E (Sphere.value 13 (h ∘ v))
      check v = sym (cong (fst E) (unbased (h ∘ v))
        ∙ Along.computes 14 2 4 (eval ∘ suspFun (h ∘ v) , refl)
        ∙ SuspendedClasses.pointed (isConnectedSubtr 3 5 (sphereConnected 7))
          (Along.ordinary 14 2 4 (eval ∘ suspFun (h ∘ v) , refl))
          (f ∘∙ (up 5 v , refl))
          (cong (λ w → up 4 (eval ∘ w)) (compose 1 h v)
            ∙ compose 4 (eval ∘ suspFun h) (suspFun v)))

      killed : Clear (S Y) → (x : fst G) → isInKer E (pos 4 ℤ[ G ]· x)
      killed clear x = T.rec (ST.squash₂ _ _) (λ { (z , t) →
        let v = j ∘ z in sym (check v
        ∙ cong (fst E) (cong (λ w → Sphere.value 13 (w ∘ z)) (sym p)
         ∙ scale 13 4 (project ∘ z) ∙ cong (pos 4 ℤ[ G ]·_) t))
        ∙ clear f ST.∣ (up 5 v , refl) ∣₂ })
        (reach x)

  module On (s : Long) where
    module A = LongMooreStages.On s using (module Z; module A₁₄; project)
    open Long s
    abstract
      covers : isConnectedFun 15 (λ x → read (P.inr x))
      covers = isConnectedComp read P.inr 15
        (isConnectedFunSubtr 15 1 read connected)
        (inrConnected 15 (λ _ → tt) a₁₄ (isConnected→isConnectedFun 15 (sphereConnected 14)))

    killed = Via.killed A.project (CircleReach.From.reach 11 (λ x → read (P.inr x)) covers) A.A₁₄.map

abstract
  fourfold : Cancel → Clear (S₊∙ 10) → Clear (S₊∙ 16) → Exponent 2 (π'Gr 17 (S₊∙ 10)) →
    (x : fst G) → isInKer E x
  fourfold cancel lo hi eight x = cancel 2 _ (sym (homPresℤ· E x (pos 4))
    ∙ T.rec (ST.squash₂ _ _) (λ s → T.rec (ST.squash₂ _ _) (λ { (h , p) →
      On.killed s h p (TwelfthCircle.On.clear s cancel lo hi eight) x })
      (LongMooreStages.On.factor s)) stages)
