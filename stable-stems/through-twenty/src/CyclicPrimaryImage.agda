{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CyclicPrimaryImage where

-- A cyclic primary source, a nonzero image of prime order and
-- exhaustion give an explicit equivalence on the target torsion.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import ChosenCharts using (C)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.CyclicPower using (module Generated)
open import ThreeByThree using (Period)
open import CyclicTests using (module Test)

module Primary (A : Group₀) (c : Comm A) (p : ℕ) where
  module K = Torsion A c p
  include : GroupHom K.group A
  include = fst , makeIsGroupHom (λ _ _ → refl)

  Spans : fst A → Type₀
  Spans t = (x : fst A) → Period p A x → Σ[ n ∈ ℕ ] pos n ℤ[ A ]· t ≡ x

  abstract
    spans : (e : GroupEquiv (C 9) K.group) → (t : fst A) →
      fst (fst (fst e) (1 , tt)) ≡ t → Spans t
    spans e t v x r = n , cong (pos n ℤ[ A ]·_) (sym v)
      ∙ sym (homPresℤ· include (Chart.generator 8 K.group e) (pos n))
      ∙ cong fst (Chart.generates 8 K.group e (x , r))
      where
      n : ℕ
      n = fst (invEq (fst e) (x , r))

module Three (A : Group₀) (c : Comm A) (x : fst A) (t : Period 3 A x)
  (nz : ¬ (x ≡ GroupStr.1g (snd A))) where
  module K = Torsion A c 3
  module M = GroupStr (snd K.group)
  module P = Generated K.group (x , t) 2 (kerGroup≡ K.scale t)
  module Three = Test 2 (1 , tt) (1 , tt)

  private
    nonzero : ¬ (isInKer P.hom (1 , tt))
    nonzero p = nz (sym (GroupStr.·IdR (snd A) x) ∙ cong fst p)

    onto : ((y : fst A) → Period 3 A y → T.∥ Σ[ n ∈ ℕ ] pos n ℤ[ A ]· x ≡ y ∥₁) →
      isSurjective P.hom
    onto cover (y , p) = T.map (λ { (n , r) → pos n ℤ[ C 3 ]· (1 , tt) ,
      homPresℤ· P.hom (1 , tt) (pos n)
        ∙ cong (pos n ℤ[ K.group ]·_) (M.·IdR (x , t))
        ∙ kerGroup≡ K.scale (homPresℤ· (Primary.include A c 3) (x , t) (pos n) ∙ r) }) (cover y p)

  chart : ((y : fst A) → Period 3 A y → T.∥ Σ[ n ∈ ℕ ] pos n ℤ[ A ]· x ≡ y ∥₁) →
    GroupEquiv (C 3) K.group
  chart a = BijectionIsoToGroupEquiv (bijIso P.hom
    (λ i r → Three.For.mono tt P.hom nonzero nonzero (r ∙ sym (IsGroupHom.pres1 (snd P.hom)))) (onto a))
