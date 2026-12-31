{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EighteenTenOutside where

-- Every right indeterminacy is the suspension of an involution:
-- on the previous diagonal both E₉ and E₁₀ are onto. Normalizing
-- by the ξ-coordinate therefore gives a specified class outside E₉.

open import Cubical.Foundations.Prelude
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.Group.Morphisms
open import StemSeven.Cyclic120 using (module Chart)

private module EighteenTenShort where
  -- The left indeterminacy is zero. Indeed W₁₀ν generates the
  -- twelfth diagonal here, and W₁₀ν³ vanishes. Postcomposing the
  -- bracket by degree two therefore gives zero. Since each double
  -- is a suspension, degree two acts additively on it.
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Equiv using (invEq)
  open import Cubical.Data.Int.Base using (pos; ℤ)
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
  open import StemThree.TwoPrimaryReadout using (multiply)
  open import HigherStems.ScalarComposition using (degree; target-degree)
  open import LowProducts using (η; ν)
  open import ThreeByThree using (Period; send)
  open import EighteenNineBound using (E₉; B; X)
  open import EighteenTenFibre using (P; module J)
  open import EighteenTenObstruction using (G; H; module Br)
  open import EighteenElevenFourth using (from-nine)
  import TwelfthTenChart as Old
  import EighteenNuCubeTest as Cube
  import EighteenTenLine as Line
  import StemSeven.EtaPre as Pre
  import HigherStems.TodaNaturality as Natural
  import EtaDoubleNull
  import TodaNullFirst
  import TodaCoset
  open IsGroupHom
  open ST using (∣_∣₂)

  module C = TodaCoset.For (η 7) G H
  private
    module A = Chart 11 C.L Old.ten
    module Right = Pre.With H
    two = degree 9 2
    action = π'∘∙Hom 27 two
    module N = Natural.Post two (η 7) G H
    module U = TodaNullFirst.At (two ∘∙ η 7) G H

    abstract
      value : isInKer C.pre A.generator
      value = cong (fst C.pre) Old.at-one ∙ sym (Right.commute J.W.w ∣ ν 14 ∣₂)
        ∙ cong (fst P) Cube.cube ∙ Line.cube

      scales : (x : fst X) → fst action (fst E₉ x) ≡ pos 2 ℤ[ B ]· fst E₉ x
      scales = ST.elim (λ _ → ST.isSetPathImplicit) λ u → target-degree u 2

  abstract
    left : (x : fst C.L) → isInKer C.pre x
    left x = cong (fst C.pre) (sym (A.generates x))
      ∙ homPresℤ· C.pre A.generator r ∙ cong (r ℤ[ B ]·_) value ∙ rUnitℤ· B r
      where
      r : ℤ
      r = pos (fst (invEq (fst Old.ten) x))

    killed : (x : fst B) → Br.Member x → isInKer action x
    killed x m = T.rec (ST.squash₂ _ _) (λ { (v , t) → sym t ∙ left v })
      (U.factors (cong ∣_∣₂ (EtaDoubleNull.target 7)) _ (N.member x m))

    period : (x : fst B) → Br.Member x → Period 4 B x
    period x m = T.rec (ST.squash₂ _ _) (λ { (v , t) →
      multiply B x 2 2 ∙ cong (pos 2 ℤ[ B ]·_) (sym t)
        ∙ sym (scales v) ∙ cong (fst action) t ∙ homPresℤ· action x (pos 2)
        ∙ cong (pos 2 ℤ[ B ]·_) (killed x m) ∙ rUnitℤ· B (pos 2) }) (from-nine x)

open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Data.Empty using (isProp⊥)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.MorphismProperties using (isPropIsInKer)
open import StableStems.ClassicalLow using (first)
open import LowProducts using (η)
open import SuspensionComposition using (module Post)
open import KernelLabels using (widen)
open import ThreeByThree using (send; Period)
open import EighteenNineBound using (E₉; B; X; d)
open import EighteenTenObstruction using (module Br; exists)
open EighteenTenShort using (module C; left; period)
open import EighteenTenCorrection using (V; action; r; normalize; independent; shift; clean)
open import StemSeven.TorsionTransfer using (module Torsion)
import StemSeven.EtaPre as Pre
import SeventeenTen as Ten
import SeventeenNineKernel as Nine
import SeventeenNineOnto
open IsGroupHom
open ST using (∣_∣₂)

private
  module A = GroupStr (snd X)
  module H = GroupStr (snd B)
  post = π'∘∙Hom 26 (η 6)
  module Bit = Chart 1 (π'Gr 9 (S₊∙ 9)) (first 6)
  four = Torsion.scale B d 4
  abstract
    two : (u : fst Nine.X) → Period 2 X (fst post (fst Nine.E₉ u))
    two = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
      send {n = 2} (Pre.With.At.by g (S₊∙ 9)) ∣ η 6 ∣₂ (Bit.period _)

    right : (z : fst C.R) → isInIm action (fst C.post z)
    right z = T.map (λ { (v , t) → (fst post (fst Nine.E₉ v) , two v) ,
      Post.natural 26 9 8 (η 6) 1 (fst Nine.E₉ v)
        ∙ cong (fst C.post) (cong (fst Ten.E₁₀) t ∙ secEq (fst Ten.step) z) })
      (SeventeenNineOnto.onto (invEq (fst Ten.step) z))

    same : (x y : Br.Candidate) → normalize (fst x) ≡ normalize (fst y)
    same (x , m) (y , n) = T.rec (H.is-set _ _) (λ { (a , b , e) →
      T.rec (H.is-set _ _) (λ { (v , f) → independent x y v (cong (x H.·_) f
        ∙ sym (H.·IdL _) ∙ cong (H._· (x H.· fst C.post b)) (sym (left a)) ∙ e) }) (right b) })
      (C.difference (x , m) (y , n))

  members : T.∥ Br.Candidate ∥₁
  members = T.map (λ { (x , m , _) → x , m }) exists

abstract
  selected : fst B
  selected = T.rec→Set H.is-set (λ c → normalize (fst c)) same members

  value : (x : fst B) → Br.Member x → selected ≡ normalize x
  value x m = cong (T.rec→Set H.is-set (λ c → normalize (fst c)) same)
    (T.squash₁ members T.∣ x , m ∣₁)

  off : isInKer r selected
  off = T.rec (isPropIsInKer r selected) (λ { (x , m , _) → cong (fst r) (value x m) ∙ clean x }) exists

  short : Period 4 B selected
  short = T.rec (H.is-set _ _) (λ { (x , m , _) →
    cong (fst four) (value x m) ∙ pres· (snd four) x (fst action (shift x))
      ∙ cong₂ H._·_ (period x m)
        (send {n = 4} E₉ (fst (shift x)) (widen X 1 2 (1 , refl) _ (snd (shift x))))
      ∙ H.·IdL _ }) exists

  outside : ¬ isInIm E₉ selected
  outside u = T.rec2 isProp⊥ (λ { (x , m , nz) (t , p) → nz T.∣ t A.· A.inv (fst (shift x)) ,
    pres· (snd E₉) _ _ ∙ cong₂ H._·_ (p ∙ value x m) (presinv (snd E₉) _)
      ∙ sym (H.·Assoc _ _ _) ∙ cong (x H.·_) (H.·InvR _) ∙ H.·IdR _ ∣₁ }) exists u
