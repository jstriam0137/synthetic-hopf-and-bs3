{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MooreCancel where

private
  module MoorePeriods where
    -- Periods in the 3-primary Moore calculation.  At the top degree
    -- the unit argument gives period three directly.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Equiv using (invEq; secEq)
    open import Cubical.Data.Int.Base using (pos)
    open import Cubical.Data.Sigma using (≡-×)
    open import Cubical.HITs.Sn.Base using (S₊∙)
    import Cubical.HITs.PropositionalTruncation as T
    import Cubical.HITs.SetTruncation as ST
    open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
    open import Cubical.Algebra.Group.Base using (GroupStr)
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
    open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom; idGroupEquiv)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
    open import StemSeven.Cyclic120 using (module Chart)
    open import EighthClassification using (C₂; Klein; eighth-stem)
    open import MooreThirteen using (M; inc; q; module Top)
    open import MooreProjection public using (fourteen; three)
    import MooreUnit
    open MooreUnit.With fourteen public using (period; six)

    private
      open IsGroupHom
      V = π'Gr 20 (S₊∙ 13)
      D = π'Gr 20 M
      i = π'∘∙Hom 20 inc
      e = eighth-stem 3

      abstract
        pair : (x : fst Klein) → pos 2 ℤ[ Klein ]· x ≡ GroupStr.1g (snd Klein)
        pair (a , b) = ≡-× (Chart.period 1 C₂ idGroupEquiv a) (Chart.period 1 C₂ idGroupEquiv b)

        eight : (x : fst V) → pos 2 ℤ[ V ]· x ≡ 1π' 21
        eight x = cong (pos 2 ℤ[ V ]·_) (sym (secEq (fst e) x))
          ∙ sym (homPresℤ· (GroupEquiv→GroupHom e) (invEq (fst e) x) (pos 2))
          ∙ cong (fst (fst e)) (pair _) ∙ pres1 (snd e)

    abstract
      top-two : (x : fst D) → isInKer (π'∘∙Hom 20 q) x → pos 2 ℤ[ D ]· x ≡ 1π' 21
      top-two x h = T.rec (ST.squash₂ _ _) (λ { (v , t) → cong (pos 2 ℤ[ D ]·_) (sym t)
        ∙ sym (homPresℤ· i v (pos 2)) ∙ cong (fst i) (eight v) ∙ pres1 (snd i) })
        (Top.kernel 20 9 4 refl refl x h)

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π'; π'-comm)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (idGroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StableStems.Range using (module Stem)
open import StemSeven.TorsionTransfer using (module Torsion)
open import StableStems.Vanishing using (fourth-stem)
open import StemThree.TwoPrimaryReadout using (multiply)
open import HigherStems.ScalarComposition using (degree)
open import HigherStems.SuspendedDegree using (suspended-source-degree)
open import HigherStems.TodaNullVariation using (module SameLeftClass)
open import SeventhSigns using (module First; module Next; module Last)
open import MooreThirteen using (M; d; q; inc; Z; G)
open import MooreLetters using (h; j; pre; module At)
import MooreShuffle
import HigherStems.TodaNaturality as Natural
import HigherStems.Toda as Toda
import TodaCoset
open ST using (∣_∣₂)
open IsGroupHom

private
  module A = GroupStr (snd Z)
  module N = GroupStr (snd Next.G)
  P = π'Gr 20 M
  module D = GroupStr (snd P)
  project = π'∘∙Hom 20 q
  include = π'∘∙Hom 23 inc
  δ = degree 22 3
  abstract
    -- The ambiguity in a coextension is killed by two, but the
    -- target of precomposition by Eα₁ is killed by three.
    compare : (x y : fst P) → fst project x ≡ fst project y → fst pre x ≡ fst pre y
    compare x y p = GroupTheory.·CancelR Z (A.inv (fst pre y))
      (sym (cong (fst pre x A.·_) (presinv (snd pre) y))
      ∙ sym (pres· (snd pre) x (D.inv y)) ∙ vanish ∙ sym (A.·InvR _))
      where
      t : fst P
      t = x D.· D.inv y
      kernel : fst project t ≡ 1π' 21
      kernel = pres· (snd project) x (D.inv y)
        ∙ cong₂ N._·_ p (presinv (snd project) y) ∙ N.·InvR _
      two : pos 2 ℤ[ Z ]· fst pre t ≡ 1π' 24
      two = sym (homPresℤ· pre t (pos 2)) ∙ cong (fst pre) (MoorePeriods.top-two t kernel)
        ∙ pres1 (snd pre)
      vanish : fst pre t ≡ 1π' 24
      vanish = sym (A.·IdR _) ∙ cong (fst pre t A.·_) (sym two) ∙ MoorePeriods.period _

    cancel : (x : fst Z) → (pos 80 ℤ[ Z ]· x) A.· x ≡ 1π' 24
    cancel x = π'-comm 22 {A = M} _ _ ∙ multiply Z x 27 3
      ∙ cong (pos 27 ℤ[ Z ]·_) (MoorePeriods.period x) ∙ rUnitℤ· Z _

module With (s : First.Signs) (t : Last.Signs) (w : At.LiftU s)
  (f : S₊∙ 20 →∙ S₊∙ 13) (e : ∣ f ∣₂ ≡ At.b s) where
  module U = At.With s w MoorePeriods.three
  module L = MooreShuffle.With f j
  module R = Toda.Bracket f j δ
  module S = Last.Signs t
  module C = TodaCoset.For (U.U ∘∙ h) j δ
  module Post = Natural.Post inc f j δ
  module From = Natural.Post U.U h j δ
  module Move = SameLeftClass (inc ∘∙ f) (U.U ∘∙ h) j δ

  private
    abstract
      zero : (x : fst Z) → fst C.pre x ≡ 1π' 24
      zero x = ST.elim {B = λ y → fst C.pre y ≡ pos 3 ℤ[ Z ]· y}
        (λ _ → ST.isSetPathImplicit) (suspended-source-degree 22 3) x ∙ MoorePeriods.period x
    module Unique = C.Read idGroupHom zero
      (λ x → cong (fst C.post) (isContr→isProp (fourth-stem 14) x _) ∙ pres1 (snd C.post))

    abstract
      right : (r : R.Candidate) → fst include (fst r) ≡ fst U.act (fst S.right)
      right (r , p) = Unique.independent
        (_ , Move.member (cong (fst (π'∘∙Hom 19 inc)) e ∙ U.product) _ (Post.member r p))
        (_ , From.member _ (snd S.right))

      left : (l : L.C.B.K.Candidate) → fst include (fst l) ≡ pos 80 ℤ[ Z ]· fst U.act (fst S.left)
      left (l , p) = T.rec2 (ST.squash₂ _ _) (λ { (v , qv , pv) (z , pz) →
        sym (GroupTheory.invInv Z _) ∙ cong A.inv (sym pv ∙ compare ∣ v ∣₂
          (pos 80 ℤ[ P ]· fst z) (qv ∙ cong (fst (fst (Stem.step 7 4))) e ∙ sym (U.top z)
          ∙ sym (homPresℤ· project (fst z) (pos 80)))
          ∙ homPresℤ· pre (fst z) (pos 80) ∙ cong (pos 80 ℤ[ Z ]·_) pz)
        ∙ cong A.inv (presinv (snd (Torsion.scale Z (π'-comm 22 {A = M}) 80)) _) ∙ GroupTheory.invInv Z _
        }) (L.lift-class l p) (U.next S.left)

  abstract
    vanishes : (l : L.C.B.K.Candidate) (r : R.Candidate) (m : fst G) →
      m ≡ GroupStr._·_ (snd G) (fst l) (fst r) → fst include m ≡ 1π' 24
    vanishes l r m p = cong (fst include) p ∙ pres· (snd include) _ _
      ∙ cong₂ A._·_ (left l ∙ sym (homPresℤ· U.act _ (pos 80))
        ∙ cong (fst U.act) (sym S.same) ∙ homPresℤ· U.act _ (pos 80)) (right r)
      ∙ cancel _
