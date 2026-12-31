{-# OPTIONS --safe --cubical --guardedness #-}
module OrderFiveMark where

-- A specified nonzero class of order five fixes the orientation of
-- a merely cyclic subgroup. Only its cardinality is used below.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (idEquiv)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (fone)
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; isInjective)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (Comm; module Torsion; Inverse; inverse)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.FiniteFamilyBound using (Bound; isPropBound)
open import StemThree.CyclicPower using (module Generated)
open import ThreeByThree using (Period)
open import PlaneExtension using (exhaust; marked)

module At {G : Group₀} (comm : Comm G) (x : fst G) (order : Period 5 G x)
  (live : ¬ (x ≡ GroupStr.1g (snd G))) where
  module K = Torsion G comm 5
  private
    module D = GroupStr (snd K.group)
    y : fst K.group
    y = x , order
    five : Period 5 K.group y
    five = kerGroup≡ K.scale
      (homPresℤ· {G = K.group} {H = G} (fst , makeIsGroupHom (λ _ _ → refl)) y (pos 5) ∙ order)
    module F = Generated K.group y 4 five

    abstract
      cancel : (i : ℕ) → Inverse 5 i → Period i K.group y → Empty.⊥
      cancel i (j , inv) t = live (cong fst
        (sym (inv K.group y five)
          ∙ cong (pos j ℤ[ K.group ]·_) t ∙ rUnitℤ· K.group (pos j)))

      mono : isInjective F.hom
      mono (0 , _) _ = refl
      mono (1 , _) p = Empty.rec (cancel 1 (inverse 5 1 1 0 refl) p)
      mono (2 , _) p = Empty.rec (cancel 2 (inverse 5 2 3 1 refl) p)
      mono (3 , _) p = Empty.rec (cancel 3 (inverse 5 3 2 1 refl) p)
      mono (4 , _) p = Empty.rec (cancel 4 (inverse 5 4 4 3 refl) p)
      mono (5 , ()) _

  module From (exists : T.∥ GroupEquiv (ℤGroup/ 5) K.group ∥₁) where
    private
      small : Bound 5 (fst K.group)
      small = T.rec (isPropBound 5 (fst K.group)) (λ e → Chart.bound 4 K.group e) exists

    chart : GroupEquiv (ℤGroup/ 5) K.group
    chart = exhaust {ℤGroup/ 5} {K.group} {5} (idEquiv _) small F.hom mono

    at-one : fst (fst (fst chart) fone) ≡ x
    at-one = cong fst (marked {ℤGroup/ 5} {K.group} {5} (idEquiv _) small F.hom mono fone ∙ D.·IdR y)
