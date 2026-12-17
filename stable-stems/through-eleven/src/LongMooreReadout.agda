{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module LongMooreReadout where

-- Read the fourfold suspension of the circle filtration in S⁶.
-- The result bounds the image of the third suspension on π₁₄(S³).
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
open import Cubical.HITs.Susp using (Susp; north; south; merid; suspFun)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Pushout as P
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
open import Cubical.Homotopy.Group.SuspensionMap using (botᵣ)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; GroupHom; isInIm)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.NineRunExcision using (up; compose)
open import StemSeven.CircleExponents using (Exponent)
open import StemSeven.ProjectiveExtension using (L; power; module Sphere)
open import StemSeven.SphereAction using (scale; module Read)
open import StemThree.FiniteFamilyBound
open import SuspensionComposition using (iterate; module Along)
open import SevenIncidence using (Long; stages)
open import LongMoorePairs using (Small)
import LongMooreStages
import LongMooreBottom as Low
import CircleReach
import SevenReflection
import SuspendedClasses

G = π'Gr 13 (S₊∙ 3)
H = π'Gr 16 (S₊∙ 6)
E = iterate 13 2 3
read : ℕ → fst G → fst H
read n x = pos n ℤ[ H ]· fst E (pos 4 ℤ[ G ]· x)

private
  module Compare {X : Pointed₀} (h : GroupHom (π'Gr 16 X) H)
    (lifted : (x : fst G) → isInIm h (fst E (pos 4 ℤ[ G ]· x))) where
    abstract
      bound : (n : ℕ) → Small n X → ImageBound 3 (read n)
      bound n p = image-via (read n) (fst h ∘ (pos n ℤ[ π'Gr 16 X ]·_))
        (λ x → T.map (λ { (v , t) → v , homPresℤ· h v (pos n)
          ∙ cong (pos n ℤ[ H ]·_) t }) (lifted x))
        (image-postcompose (pos n ℤ[ π'Gr 16 X ]·_) (fst h) p)

  eval : Susp L → S₊ 3
  eval north = north
  eval south = north
  eval (merid u i) = u i

  abstract
    unbased : (v : S₊ 13 → L) → Sphere.value 12 v ≡ ST.∣ (eval ∘ suspFun v , refl) ∣₂
    unbased v = Tr.rec (ST.squash₂ _ _) (λ p →
      Read.pointed 12 (v , p) ∙ SuspendedClasses.pointed (isConnectedSubtr 3 1 (sphereConnected 3))
        (botᵣ {A = S₊∙ 2} 13 (v , p)) (eval ∘ suspFun v , refl)
        (funExt λ { north → refl ; south → refl ; (merid x i) → refl }))
      (fst (isConnectedPath 1 (isConnectedSubtr 2 1 (isConnectedPath 3 (sphereConnected 3) _ _))
        (v (ptSn 13)) refl))

  module On (s : Long) where
    module A = LongMooreStages.On s
    module R = SevenReflection.On s
    module With (h : A.Z.B → L) (p : power 4 ∘ A.project ≡ h ∘ A.A₁₄.map) where
      f : A.X →∙ S₊∙ 6
      f = up 3 (eval ∘ suspFun h) , refl
      send = π'∘∙Hom 16 f

      abstract
        check : (v : S₊ 13 → A.Z.B) →
          fst send ST.∣ (up 4 v , refl) ∣₂ ≡ fst E (Sphere.value 12 (h ∘ v))
        check v = sym (cong (fst E) (unbased (h ∘ v))
          ∙ Along.computes 13 2 3 (eval ∘ suspFun (h ∘ v) , refl)
          ∙ SuspendedClasses.pointed (isConnectedSubtr 3 4 (sphereConnected 6))
            (Along.ordinary 13 2 3 (eval ∘ suspFun (h ∘ v) , refl))
            (f ∘∙ (up 4 v , refl))
            (cong (λ w → up 3 (eval ∘ w)) (compose 1 h v)
              ∙ compose 3 (eval ∘ suspFun h) (suspFun v)))

        lifted : (x : fst G) → isInIm send (fst E (pos 4 ℤ[ G ]· x))
        lifted x = T.map (λ { (z , t) →
          let v = A.A₁₄.map ∘ P.inr ∘ z in ST.∣ (up 4 v , refl) ∣₂ , check v
          ∙ cong (fst E) (cong (λ w → Sphere.value 12 (w ∘ P.inr ∘ z)) (sym p)
           ∙ scale 12 4 (R.project ∘ z) ∙ cong (pos 4 ℤ[ G ]·_) t) })
          (CircleReach.From.reach 10 R.to-R R.covers x)

abstract
  bound : GroupEquiv (ℤGroup/ 240) Low.A → Exponent 2 (π'Gr 16 (S₊∙ 9)) → ImageBound 3 (read 8960)
  bound e b = T.rec (isPropImageBound 3 (read 8960)) (λ s →
    T.rec (isPropImageBound 3 (read 8960)) (λ { (h , p) → Compare.bound {LongMooreStages.On.X s}
      (On.With.send s h p) (On.With.lifted s h p) 8960 (LongMooreStages.On.bound s e b) })
      (LongMooreStages.On.factor s)) stages
