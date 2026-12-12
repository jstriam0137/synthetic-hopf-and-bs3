{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.ThirdCoextension where

-- On the (5,6) pair, a degree of either sign suffices. The projection
-- of the coextension is exactly the suspension of the original class.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (retEq)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Nat using (snotz)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.Pushout as P
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemSeven.ThirdMap public using (D; G; H; Degree; step)
open import StemSeven.ThirdMap using (null; faithful)
open import StemSeven.SphereCoextension using (module Over)

projection : (f : S₊∙ 5 →∙ S₊∙ 5) → P.cofib∙ (fst f) →∙ S₊∙ 6
projection f = Over.projection {m = 7} f

ExactThree : fst H → Type₀
ExactThree x = (pos 3 ℤ[ H ]· x ≡ 1π' 9) × (¬ x ≡ 1π' 9)

Witness : (f : S₊∙ 5 →∙ S₊∙ 5) → Type₀
Witness f = T.∥ Σ[ y ∈ (S₊∙ 9 →∙ P.cofib∙ (fst f)) ] ExactThree ST.∣ projection f ∘∙ y ∣₂ ∥₁

abstract
  extend : (f : S₊∙ 5 →∙ S₊∙ 5) → Degree f → (a : fst G) → pos 3 ℤ[ G ]· a ≡ 1π' 8 →
    T.∥ Σ[ y ∈ (S₊∙ 9 →∙ P.cofib∙ (fst f)) ] ST.∣ projection f ∘∙ y ∣₂ ≡ fst step a ∥₁
  extend f d a p = Over.extend {m = 7} f a (null f d a p)

  exact : (a : fst G) → pos 3 ℤ[ G ]· a ≡ 1π' 8 → ¬ a ≡ 1π' 8 → ExactThree (fst step a)
  exact a p nz = (sym (homPresℤ· step a (pos 3)) ∙ cong (fst step) p ∙ IsGroupHom.pres1 (snd step)) ,
    λ q → nz (faithful a q)

  exists : (f : S₊∙ 5 →∙ S₊∙ 5) → Degree f → (a : fst G) → pos 3 ℤ[ G ]· a ≡ 1π' 8 →
    ¬ a ≡ 1π' 8 → Witness f
  exists f d a p nz = T.map (λ { (y , e) → y , subst ExactThree (sym e) (exact a p nz) })
    (extend f d a p)

  from-nu : (f : S₊∙ 5 →∙ S₊∙ 5) → Degree f → (ν : fst G) → pos 24 ℤ[ G ]· ν ≡ 1π' 8 →
    ¬ pos 8 ℤ[ G ]· ν ≡ 1π' 8 → Witness f
  from-nu f d ν p = exists f d (pos 8 ℤ[ G ]· ν) (sym (multiply G ν 3 8) ∙ p)

module Chart (e : GroupEquiv (ℤGroup/ 24) G) where
  private
    h = GroupEquiv→GroupHom e
    z = GroupStr.1g (snd (ℤGroup/ 24))
  α : fst G
  α = fst h (8 , tt)

  abstract
    period : pos 3 ℤ[ G ]· α ≡ 1π' 8
    period = sym (homPresℤ· h (8 , tt) (pos 3)) ∙ IsGroupHom.pres1 (snd h)

    detects : ¬ α ≡ 1π' 8
    detects p = snotz (cong fst (sym (retEq (fst e) (8 , tt))
      ∙ cong (Cubical.Foundations.Equiv.invEq (fst e)) (p ∙ sym (IsGroupHom.pres1 (snd h)))
      ∙ retEq (fst e) z))

    solve : (f : S₊∙ 5 →∙ S₊∙ 5) → Degree f → Witness f
    solve f d = exists f d α period detects
