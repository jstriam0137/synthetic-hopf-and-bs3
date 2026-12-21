{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FreeCell where

-- The third attaching class generates a free cyclic subgroup.
-- A relation would give a sphere in the third stage of nonzero
-- top degree. But π₁₃(S⁵) has exponent two.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (cong-∙; rUnit)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Data.Int using (ℤ; pos; ·Comm; ·suc→0; isIntegralℤ; isSetℤ)
open import Cubical.Data.Nat using (snotz; ℕ; suc)
import Cubical.Data.Empty
import Cubical.Foundations.HLevels
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn using (S₊; S₊∙)
open import Cubical.HITs.Susp using (toSuspPointed; north; south; merid; suspFun; suspFun∙; suspFunIdFun)
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
import Cubical.Homotopy.Loopspace
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ-gen-by-idfun; πₙ'Sⁿ≅ℤ; πₙ'Sⁿ≅ℤ-idfun∙)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom; bot□)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; distrℤ·; ℤ·≡·; rUnitℤ·)
open import StemSeven.JamesMixedBoundary using (Cone; collapse)
open import StemSeven.JamesBoundary using (third-attaching)
open import StemSeven.Cyclic120 using (module Chart)
open import SevenFibreHopf using (module Adj)
open import ThirdCyclic using (H; t)
open import LowClassification using (thirteen-five)
open import CubicJamesMap using (X; Z; cubic; realize; η; Reading; top)
import StemSeven.EtaPre as Pre
import StemSeven.JamesReading as J
import StemSeven.JamesFiniteNull as N
open ST using (∣_∣₂)
open IsGroupHom

axis : GroupHom ℤGroup H
axis = (_ℤ[ H ]· t) , makeIsGroupHom (distrℤ· H t)

private
  module U = Adj (S₊∙ 4) 11
  module V = Adj (S₊∙ 12) 11
  A = π'Gr 10 (S₊∙ 11)
  B = π'Gr 11 (S₊∙ 12)
  C = π'Gr 11 X
  D = π'Gr 11 Z
  E = suspMapπ'Hom {A = S₊∙ 11} 10
  evaluate = π'∘∙Hom 11 cubic
  module Identity (n : ℕ) where
    module W = Adj (S₊∙ (suc n)) n
    coord = GroupIso→GroupHom (πₙ'Sⁿ≅ℤ (suc n))
    s = toSuspPointed (S₊∙ (suc n))
    G = π'Gr n (Cubical.Homotopy.Loopspace.Ω (S₊∙ (suc (suc n))))
    abstract
      inner : fst W.up ∣ s ∣₂ ≡ ∣ idfun∙ (S₊∙ (suc (suc n))) ∣₂
      inner = cong (fst W.up) (cong ∣_∣₂ (sym (∘∙-idˡ s)))
        ∙ sym (cong ∣_∣₂ (bot□ {A = S₊∙ (suc n)} n (idfun∙ _)))
        ∙ cong ∣_∣₂ (sym (Pre.With.to-normal (idfun∙ (S₊∙ (suc n)))) ∙ ΣPathP (suspFunIdFun , refl))

      witness : Σ[ v ∈ GroupHom G ℤGroup ] fst v ∣ s ∣₂ ≡ pos 1
      witness = compGroupHom W.up coord , cong (fst coord) inner ∙ πₙ'Sⁿ≅ℤ-idfun∙ (suc n)

  number : GroupHom D ℤGroup
  number = fst (Identity.witness 11)
  unit : fst number ∣ η ∣₂ ≡ pos 1
  unit = snd (Identity.witness 11)
  post = π'∘∙Hom 10 third-attaching

  abstract
    torsion : (x : fst C) → pos 2 ℤ[ C ]· x ≡ 1π' 12
    torsion x = isoFunInjective (fst U.adj) _ _ (homPresℤ· U.up x (pos 2)
      ∙ Chart.period 1 (π'Gr 12 (S₊∙ 5)) thirteen-five (fst U.up x) ∙ sym (pres1 (snd U.up)))

    zero : (x : fst C) → fst number (fst evaluate x) ≡ pos 0
    zero x = ·suc→0 (fst f x) 1 (·Comm (fst f x) (pos 2) ∙ ℤ·≡· (pos 2) (fst f x)
      ∙ sym (homPresℤ· f x (pos 2)) ∙ cong (fst f) (torsion x) ∙ pres1 (snd f))
      where
      f : GroupHom C ℤGroup
      f = compGroupHom evaluate number


  module At (reading : Reading) where
    r = fst reading
    a = fst (snd reading)
    p = fst (snd (snd reading))
    q = snd (snd (snd reading))
    b : S₊∙ 12 →∙ Z
    b = r , funExt⁻ q north ∙ snd η
    g : S₊∙ 12 →∙ S₊∙ 12
    g = suspFun a , refl
    f = π'∘∙Hom 11 b

    abstract
      live : fst number ∣ b ∣₂ ≡ pos 0 → Cubical.Data.Empty.⊥
      live t₀ = snotz (cong Cubical.Data.Int.abs (sym unit ∙ cong (fst number)
        (cong ∣_∣₂ (→∙Homogeneous≡ {f∙ = η} {g∙ = b ∘∙ g} (isHomogeneousPath _ _) (sym q))
          ∙ cong (fst f) (snd index) ∙ homPresℤ· f ∣ idfun∙ _ ∣₂ (fst index)
          ∙ cong (fst index ℤ[ D ]·_) (cong ∣_∣₂ (∘∙-idˡ b)))
        ∙ homPresℤ· number ∣ b ∣₂ (fst index)
        ∙ cong (fst index ℤ[ ℤGroup ]·_) t₀ ∙ rUnitℤ· ℤGroup _))
        where
        index : Σ[ k ∈ ℤ ] ∣ g ∣₂ ≡ k ℤ[ B ]· ∣ idfun∙ _ ∣₂
        index = πₙ'Sⁿ-gen-by-idfun 11 ∣ g ∣₂

    module Along (α : S₊∙ 11 →∙ S₊∙ 11)
      (h : third-attaching ∘∙ α ≡ const∙ _ _) where
      y : S₊ 12 → Cone
      y north = P.inr (pt J.stage)
      y south = P.inl tt
      y (merid u i) = (P.push (fst α u) ∙ cong P.inr (λ j → fst (h j) u)) (~ i)
      v : S₊∙ 12 →∙ X
      v = realize ∘ y , cong (λ z → fst z (pt J.stage)) N.read-agrees ∙ snd J.read-word

      abstract
        projection : collapse ∘ y ≡ suspFun (fst α)
        projection = funExt eq
          where
          eq : (z : S₊ 12) → collapse (y z) ≡ suspFun (fst α) z
          eq north = refl
          eq south = refl
          eq (merid x i) j = (cong-∙ collapse (P.push (fst α x)) (cong P.inr (λ k → fst (h k) x))
            ∙ sym (rUnit (sym (merid (fst α x))))) j (~ i)

        vanishes : fst number (fst f (fst E ∣ α ∣₂)) ≡ pos 0
        vanishes = cong (fst number) (sym (cong ∣_∣₂ (→∙Homogeneous≡
          {f∙ = cubic ∘∙ v} {g∙ = b ∘∙ Cubical.Homotopy.Group.SuspensionMap.suspMap 10 α}
          (isHomogeneousPath _ _) (cong (_∘ y) p ∙ cong (r ∘_) projection
            ∙ cong (λ z → r ∘ fst z) (Pre.With.to-normal α))))) ∙ zero ∣ v ∣₂

    abstract
      vanish : (x : fst A) → isInKer post x → fst number (fst f (fst E x)) ≡ pos 0
      vanish = ST.elim (λ _ → Cubical.Foundations.HLevels.isSetΠ λ _ → isProp→isSet (isSetℤ _ _))
        λ α e → T.rec (isSetℤ _ _) (Along.vanishes α) (Iso.fun ST.PathIdTrunc₀Iso e)

      faithful : isInjective axis
      faithful k z = isIntegralℤ (fst number ∣ b ∣₂) k (·Comm (fst number ∣ b ∣₂) k ∙ ℤ·≡· k (fst number ∣ b ∣₂)
        ∙ sym (homPresℤ· m ∣ idfun∙ _ ∣₂ k ∙ cong (k ℤ[ ℤGroup ]·_) mark)
        ∙ vanish (k ℤ[ A ]· ∣ idfun∙ (S₊∙ 11) ∣₂) (homPresℤ· post ∣ idfun∙ _ ∣₂ k
           ∙ cong (k ℤ[ H ]·_) (cong ∣_∣₂ (∘∙-idˡ third-attaching)) ∙ z)) live
        where
        m : GroupHom A ℤGroup
        m = compGroupHom E (compGroupHom f number)
        mark : fst m ∣ idfun∙ _ ∣₂ ≡ fst number ∣ b ∣₂
        mark = cong (fst number) (cong (fst f) (cong ∣_∣₂
          (sym (Pre.With.to-normal (idfun∙ (S₊∙ 11))) ∙ ΣPathP (suspFunIdFun , refl)))
          ∙ cong ∣_∣₂ (∘∙-idˡ b))

abstract
  injective : isInjective axis
  injective k p = T.rec (isSetℤ _ _) (λ u → At.faithful u k p) top
