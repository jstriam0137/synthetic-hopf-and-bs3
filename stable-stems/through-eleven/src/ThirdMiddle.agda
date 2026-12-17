{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirdMiddle where

-- The middle bracket has nonzero residue for either sign of each input.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Homotopy.Group.Base using (π'-comm; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (module Torsion; eight)
open import StemSeven.ThirdBound using (third)
open import StemThree.FiniteFamilyBound using (Bound; ImageBound; image-via; image-postcompose)
open import HigherStems.HopfPrimary using (module Three)
open import HigherStems.ScalarComposition using (degree; source-degree; target-degree)
open import DegreeEndpoints using (Zero; module At)
import StemSeven.ThirdChart as Chart
import Cubical.HITs.PropositionalTruncation as T

open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.HITs.PropositionalTruncation as T using ()
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Data.Empty using (isProp⊥)
open import Cubical.Data.Unit using (tt)
open import Cubical.Algebra.Group.Morphisms using (isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (idGroupHom)
open import Cubical.Homotopy.Group.Base using (π'∘∙Hom)
open import StableStems.Vanishing using (fourth-stem)
open import ThirdEndpoints using (F; G; module Y; module Z)
open import BetaOne as B using (α₁)
open import BetaResidue using (read)
import HigherStems.TodaNaturality as Natural
import HigherStems.TodaNullVariation as Variation
import HigherStems.Toda as Toda
import HopfKernel.Brunerie as Whitehead
import TodaCoset
open import HigherStems.SuspendedDegree using (ordinary-source-degree)
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Morphisms using (GroupHom)
open import SuspensionComposition using (iterate)
import StemSeven.ThirdWitness as W
import StemSeven.FixedThird as F
import MooreTodaRaise as Moore
import TodaDegreeSum

private
  module A = Whitehead.Critical 6
  H = TodaDegreeSum.H
  module X = GroupStr (snd H)
  f = α₁ 4
  g = α₁ 7
  d = degree 11 3
  open IsGroupHom
  module MM = Toda.Bracket f d g
  module Reach (j : ℕ) (u : F) (v : G) where
    module C = TodaCoset.For u d v
    module L = C.Read idGroupHom
      (λ a → cong (fst C.pre) (isContr→isProp (fourth-stem 3) a _) ∙ pres1 (snd C.pre))
      (λ b → cong (fst C.post) (isContr→isProp (fourth-stem 6) b _) ∙ pres1 (snd C.post))

  abstract
    target : (n : ℕ) (x : fst H) → fst (π'∘∙Hom 15 (degree 8 n)) x ≡ pos n ℤ[ H ]· x
    target n x = T.rec (X.is-set _ _) (λ { (v , e) → cong (fst (π'∘∙Hom 15 (degree 8 n))) (sym e)
      ∙ prove v ∙ cong (pos n ℤ[ H ]·_) e }) (A.suspension-onto x)
      where
      prove : (v : fst A.G) → fst (π'∘∙Hom 15 (degree 8 n)) (fst A.E v) ≡ pos n ℤ[ H ]· fst A.E v
      prove = ST.elim (λ _ → ST.isSetPathImplicit) λ v → target-degree v n

    letter : (f : F) (n : ℕ) → ST.∣ degree 8 n ∘∙ f ∣₂ ≡ pos n ℤ[ Y.G ]· ST.∣ f ∣₂
    letter f n = prove ST.∣ f ∣₂
      where
      open import Cubical.Foundations.Equiv using (_≃_)
      e : fst (Three.G 3) ≃ fst Y.G
      e = fst (Three.step 3)
      open import Cubical.Homotopy.Group.Base using (π'∘∙Hom)
      open import Cubical.Algebra.Group.Morphisms using (GroupHom)
      p : GroupHom Y.G Y.G
      p = π'∘∙Hom 11 (degree 8 n)
      prove : (x : fst Y.G) → fst p x ≡ pos n ℤ[ Y.G ]· x
      prove x = subst (λ u → fst p u ≡ pos n ℤ[ Y.G ]· u) (secEq e x)
        (ST.elim {B = λ v → fst p (fst e v) ≡ pos n ℤ[ Y.G ]· fst e v}
          (λ _ → ST.isSetPathImplicit) (λ v → target-degree v n) (invEq e x))

  Killed : (G : Group₀) → fst G → Type₀
  Killed G x = pos 3 ℤ[ G ]· x ≡ GroupStr.1g (snd G)

  abstract
    scale-period : {A B : Group₀} (f : GroupHom A B) (x y : fst A) →
      x ≡ y → Killed A y → Killed B (fst f x)
    scale-period {A} f x y e p = sym (homPresℤ· f x (pos 3))
      ∙ cong (fst f) (cong (pos 3 ℤ[ A ]·_) e ∙ p) ∙ pres1 (snd f)

  module Inputs (a : Moore.Factor) (b : Moore.Right) where
    module M = Moore.At a b
    abstract
      left : Y.Killed ∣ M.left ∣₂
      left = scale-period (iterate 5 2 6) ∣ fst a ∣₂ W.element (snd a) W.period

      right : Z.Killed ∣ M.right ∣₂
      right = scale-period (iterate 7 4 7) ∣ fst b ∣₂ (fst F.α) (snd b) (fst (snd F.α))

  module Change (u : F) (v : G) (ku : Y.Killed ∣ u ∣₂) (kv : Z.Killed ∣ v ∣₂) where
    a = Y.multiple ∣ f ∣₂ ∣ u ∣₂ (B.three 4 , B.nonzero 4) ku
    b = Z.multiple ∣ g ∣₂ ∣ v ∣₂ (B.three 7 , B.nonzero 7) kv
    h = degree 8 (fst a)
    k = degree 14 (fst b)
    module P = Natural.Post h f d g
    module Q = Natural.Pre u d g k
    module L = Variation.SameLeftClass (h ∘∙ f) u d g
    module R = Natural.SameRightClass u d (g ∘∙ k) v
    module WW = Reach 0 u v

    abstract
      pre : (z : fst H) → Q.class-map z ≡ pos (fst b) ℤ[ H ]· z
      pre = ST.elim (λ _ → ST.isSetPathImplicit) (ordinary-source-degree 14 (fst b))

      send : (c : MM.Candidate) → isInKer read (fst c) →
        (y : fst H) → Toda.Bracket.Member u d v y → isInKer read y
      send (x , m) e y n = cong (fst read) (WW.L.independent (y , n) (Q.class-map z , rr))
        ∙ cong (fst read) (pre z) ∙ homPresℤ· read _ (pos (fst b)) ∙ cong (pos (fst b) ℤ[ H ]·_)
          (cong (fst read) (target (fst a) x) ∙ homPresℤ· read x (pos (fst a))
            ∙ cong (pos (fst a) ℤ[ H ]·_) e ∙ rUnitℤ· H (pos (fst a))) ∙ rUnitℤ· H (pos (fst b))
        where
        z : fst H
        z = fst (π'∘∙Hom 15 h) x
        rr : Toda.Bracket.Member u d v (Q.class-map z)
        rr = R.member (source-degree 14 (fst b) g ∙ snd b) _
          (Q.member _ (L.member (letter f (fst a) ∙ snd a) _ (P.member _ m)))

abstract
  live : (c : MM.Candidate) → ¬ isInKer read (fst c)
  live c q = T.rec isProp⊥ (λ { (a , b) → proof a b }) Moore.factors
    where
    proof : Moore.Factor → Moore.Right → Cubical.Data.Empty.⊥
    proof a b = T.rec isProp⊥ (λ { (x , m , nz) → nz
      (Change.send M.left M.right V.left V.right c q x m) }) M.detected
      where
      module M = Moore.At a b
      module V = Inputs a b
