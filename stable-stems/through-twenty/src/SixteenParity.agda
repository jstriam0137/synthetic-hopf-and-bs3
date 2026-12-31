{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixteenParity where

-- The parity of ⟨2,8σ₂,ν⟩ on the nine-sphere is independent of
-- both nullhomotopies. The right variation is twice a class since
-- every element desuspends. The left variation has order at most two.
open import Cubical.Foundations.Prelude hiding (Cube)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.Data.Empty
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_; ℤ/2-elim)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (module Torsion)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send; Period)
open import LowProducts using (ν)
open import HigherStems.HopfPrimary using (ν₂-class)
open import HigherStems.ScalarComposition using (degree; source-degree; target-degree)
open import HigherStems.SuspendedDegree using (ordinary-source-degree)
open import SixteenSlide using (Y; a; h; exists; module B)
import HigherStems.Toda as Toda
import HigherStems.TodaNaturality as Natural
import EighthClassification as Eight
import ElevenStability as Eleven
import ElevenExponent
import ZetaDescent as Z
import TodaCoset
open ST using (∣_∣₂)

module Symbol = Toda.Bracket (degree 8 2) a (ν 11)
private
  module C = TodaCoset.For (degree 8 2) a h using (module Read; L; post; pre)
  module P = Natural.Pre (degree 8 2) a (ν 11) (degree 18 9) using (class-map; member)
  module R = Natural.SameRightClass (degree 8 2) a (ν 11 ∘∙ degree 18 9) h using (member)
  D = ℤGroup/ 2
  module U = GroupStr (snd D)
  test = Torsion.scale Y (π'-comm 18 {A = S₊∙ 9}) 252
  nine = Torsion.scale Y (π'-comm 18 {A = S₊∙ 9}) 9

  abstract
    two : (x : fst D) → Period 2 D x
    two x = cong (x U.·_) (U.·IdR x) ∙ ℤ/2-elim {A = λ y → y U.· y ≡ U.1g} refl refl x

    product : {G H : Group₀} (k : ℕ) → ((x : fst G) → Period k G x) →
      ((x : fst H) → Period k H x) → (x : fst (DirProd G H)) → Period k (DirProd G H) x
    product {G} {H} k l r x = ≡-×
      (homPresℤ· p x (pos k) ∙ l _) (homPresℤ· q x (pos k) ∙ r _)
      where
      p : GroupHom (DirProd G H) G
      p = fst , makeIsGroupHom (λ _ _ → refl)
      q : GroupHom (DirProd G H) H
      q = snd , makeIsGroupHom (λ _ _ → refl)

    along : {G H : Group₀} (k : ℕ) (e : GroupEquiv G H) →
      ((x : fst G) → Period k G x) → (x : fst H) → Period k H x
    along {G} {H} k e p x = subst (Period k H) (secEq (fst e) x)
      (send {n = k} (GroupEquiv→GroupHom e) (invEq (fst e) x) (p _))

    left : (x : fst C.L) → fst test (fst C.pre x) ≡ GroupStr.1g (snd Y)
    left x = multiply Y (fst C.pre x) 126 2
      ∙ cong (pos 126 ℤ[ Y ]·_) (send {n = 2} C.pre x
        (along 2 Eight.seventeen-nine (product 2 two (product 2 two two)) x))
      ∙ rUnitℤ· Y (pos 126)

    period : (x : fst Y) → Period 504 Y x
    period = along 504 Eleven.nine (product 504
      (λ x → multiply D x 252 2 ∙ cong (pos 252 ℤ[ D ]·_) (two x) ∙ rUnitℤ· D (pos 252))
      ElevenExponent.period)

    twice : (x : fst Y) → fst C.post x ≡ pos 2 ℤ[ Y ]· x
    twice x = T.rec (ST.squash₂ _ _) (λ { (v , e) → subst
      (λ z → fst C.post z ≡ pos 2 ℤ[ Y ]· z) e
      (ST.elim {B = λ w → fst C.post (fst (suspMapπ'Hom 18) w) ≡ pos 2 ℤ[ Y ]· fst (suspMapπ'Hom 18) w} (λ _ → ST.isSetPathImplicit) (λ t → target-degree t 2) v) }) (Z.onto-eight x)

    right : (x : fst Y) → fst test (fst C.post x) ≡ GroupStr.1g (snd Y)
    right x = cong (fst test) (twice x) ∙ sym (multiply Y x 252 2) ∙ period x

    then-nine : ∣ ν 11 ∘∙ degree 18 9 ∣₂ ≡ ∣ h ∣₂
    then-nine = source-degree 18 9 (ν 11)
      ∙ sym (cong (fst (suspMapπ'Hom 17)) (ν₂-class 10)
        ∙ homPresℤ· (suspMapπ'Hom 17) ∣ ν 10 ∣₂ (pos 9))

    scaled : (x : fst Y) → P.class-map x ≡ fst nine x
    scaled = ST.elim (λ _ → ST.isSetPathImplicit) (ordinary-source-degree 18 9)

  module Read = C.Read test left right using (independent)

abstract
  detects : (x : fst Y) → Symbol.Member x → ¬ Period 252 Y x
  detects x m z = T.rec Cubical.Data.Empty.isProp⊥ (λ { (y , p , n) →
    n (Read.independent (y , p) (fst nine x , subst B.Member (scaled x)
      (R.member then-nine _ (P.member x m))) ∙ send {n = 252} nine x z) }) exists
