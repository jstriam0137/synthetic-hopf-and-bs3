{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirdSigned where

private
  module ThirdReverse where
    -- Reverse the companion Toda bracket using the S²⁴ pairing.
    -- The two dual α maps are known up to independent signs. This
    -- suffices because the zero value transports along both axes.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Pointed
    open import Cubical.Data.Int.Base using (pos)
    open import Cubical.Data.Sigma using (_×_)
    open import Cubical.Relation.Nullary using (¬_)
    open import Cubical.HITs.Sn.Base using (S₊∙)
    open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
    import Cubical.HITs.PropositionalTruncation as T
    open import Cubical.Homotopy.Connected using (isConnectedSuc→isSurjection)
    open import Cubical.Homotopy.Group.Base using (1π')
    open import HigherStems.ScalarComposition using (degree; source-degree)
    open import DegreeEndpoints using (Zero)
    open import ThirdEndpoints using (F; G; module Y; module Z; module Change)
    open import BetaOne as B using (α₁)
    import TodaReversal
    import SphereDual

    private
      W = S₊∙ 24
      f = α₁ 4
      g = α₁ 7
      d = degree 14 3
      d' = degree 8 3
      module Dual = TodaReversal.Dual W
      module Triple = TodaReversal.For d' f g W
      module Standard = Triple.Standard (Dual.homogeneous (S₊∙ 11)) (Dual.homogeneous (S₊∙ 14))
      bottom = SphereDual.Sphere.chart 14 9
      middle = SphereDual.Sphere.chart 11 12
      top = SphereDual.Sphere.chart 8 15
      module Test = Standard.Test bottom
      module Pair = SphereDual.Pairing W
      module Left = Pair.Detect {A = S₊∙ 12} bottom top (Dual.homogeneous (S₊∙ 14))
        (SphereDual.maps-connected 14 7 15 (13 , refl)) (SphereDual.maps-connected 8 13 12 (4 , refl))
      module Right = Pair.Detect {A = S₊∙ 15} middle middle (Dual.homogeneous (S₊∙ 11))
        (SphereDual.maps-connected 11 10 12 (10 , refl)) (SphereDual.maps-connected 11 10 15 (7 , refl))
      module Output = Pair.Detect {A = S₊∙ 16} bottom top (Dual.homogeneous (S₊∙ 14))
        (SphereDual.maps-connected 14 7 15 (13 , refl)) (SphereDual.maps-connected 8 13 16 (0 , refl))

      module Lifted (v : G) (w : F)
        (a : middle ∘∙ v ≡ Dual.pre f ∘∙ bottom)
        (b : top ∘∙ w ≡ Dual.pre g ∘∙ middle) where
        module R = Test.Realization w v d bottom middle top

        abstract
          first : Z.Exact ∣ v ∣₂
          first =
            (sym (source-degree 14 3 v)
              ∙ SphereDual.faithful (middle ∘∙_) (SphereDual.maps-connected 11 10 15 (7 , refl))
                ∣ v ∘∙ degree 14 3 ∣₂ (1π' 15)
                (cong ∣_∣₂ (sym (∘∙-assoc middle v (degree 14 3)) ∙ cong (_∘∙ degree 14 3) a)
                  ∙ SphereDual.period 10 14 3 f bottom (source-degree 11 3 f ∙ B.three 4)
                  ∙ sym (cong ∣_∣₂ (snd (post∘∙ _ middle))))) ,
            λ e → Left.nonzero (Dual.homogeneous (S₊∙ 11)) f (B.nonzero 4)
              (sym (cong ∣_∣₂ a) ∙ cong (ST.map (middle ∘∙_)) e ∙ cong ∣_∣₂ (snd (post∘∙ _ middle)))

          second : Y.Exact ∣ w ∣₂
          second =
            (sym (source-degree 11 3 w)
              ∙ SphereDual.faithful (top ∘∙_) (SphereDual.maps-connected 8 13 12 (4 , refl))
                ∣ w ∘∙ degree 11 3 ∣₂ (1π' 12)
                (cong ∣_∣₂ (sym (∘∙-assoc top w (degree 11 3)) ∙ cong (_∘∙ degree 11 3) b)
                  ∙ SphereDual.period 13 11 3 g middle (source-degree 14 3 g ∙ B.three 7)
                  ∙ sym (cong ∣_∣₂ (snd (post∘∙ _ top))))) ,
            λ e → Right.nonzero (Dual.homogeneous (S₊∙ 14)) g (B.nonzero 7)
              (sym (cong ∣_∣₂ b) ∙ cong (ST.map (top ∘∙_)) e ∙ cong ∣_∣₂ (snd (post∘∙ _ top)))

          zero : Test.image (1π' 16) ≡ R.evaluate (1π' 16)
          zero = Output.zero-image (Dual.homogeneous (S₊∙ 15))
            ∙ sym (cong Test.Out.classes (cong ∣_∣₂ (snd (post∘∙ (S₊∙ 16) top)))
              ∙ cong ∣_∣₂ (Pair.Zero.exchange-zero (S₊∙ 15) (S₊∙ 15)))

          reverse : Zero d' f g → Zero w v d
          reverse z = T.rec T.squash₁ (λ { (y , p , q) → subst R.Opposite.Member
            (SphereDual.faithful (top ∘∙_) (SphereDual.maps-connected 8 13 16 (0 , refl))
              y (1π' 16) (Test.Out.faithful (ST.map (top ∘∙_) y) (ST.map (top ∘∙_) (1π' 16))
                (sym q ∙ zero))) p })
            (R.reverse (cong ∣_∣₂ (SphereDual.Degree.commute W 7 14 3 bottom))
              (sym (cong ∣_∣₂ a)) (sym (cong ∣_∣₂ b))
              (SphereDual.lifts 11 10 15 (7 , refl)) (SphereDual.lifts 8 13 15 (1 , refl)) (1π' 16) z)

    abstract
      to-right : Zero d' f g → Zero f g d
      to-right z = T.rec2 T.squash₁ (λ { (a , p) (b , q) →
        Change.right b f a g (Lifted.second a b p q) (Lifted.first a b p q) (B.three 4) (B.three 7)
          (Lifted.reverse a b p q z) })
        (isConnectedSuc→isSurjection (SphereDual.maps-connected 11 10 15 (7 , refl)) (Dual.pre f ∘∙ bottom))
        (isConnectedSuc→isSurjection (SphereDual.maps-connected 8 13 12 (4 , refl)) (Dual.pre g ∘∙ middle))

private
  module ThirdResidueSigns where
    -- For a ternary residue map, a sum of two nonzero values can
    -- be nonzero only when the two summands agree.
    open import Cubical.Foundations.Prelude
    open import Cubical.Data.Nat.Base using (ℕ; suc)
    open import Cubical.Data.Int.Base using (pos)
    open import Cubical.Data.Fin.Base using (Fin)
    open import Cubical.Data.Sigma using (_×_)
    open import Cubical.Data.Unit using (tt)
    import Cubical.Data.Empty as Empty
    open import Cubical.Relation.Nullary using (¬_)
    open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInKer)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
    import TodaTorsion

    module At {G : Group₀} (f : GroupHom G G) (x : fst G)
      (gen : (v : fst G) → Σ[ n ∈ ℕ ] pos n ℤ[ G ]· x ≡ v)
      (p : pos 3 ℤ[ G ]· fst f x ≡ GroupStr.1g (snd G)) where
      private
        module T = TodaTorsion.CyclicImage f x gen 1 p
        module U = GroupStr (snd G)
        open IsGroupHom
        open U using (_·_; 1g)
        abstract
          same : (i j : Fin 3) → ¬ (T.map i ≡ 1g) → ¬ (T.map j ≡ 1g) →
            ¬ (T.map i · T.map j ≡ 1g) → T.map i ≡ T.map j
          same (0 , _) _ a _ _ = Empty.rec (a (pres1 (snd T.hom)))
          same _ (0 , _) _ b _ = Empty.rec (b (pres1 (snd T.hom)))
          same (1 , _) (1 , _) _ _ _ = refl
          same (2 , _) (2 , _) _ _ _ = refl
          same (1 , _) (2 , _) _ _ c = Empty.rec
            (c (sym (pres· (snd T.hom) (1 , tt) (2 , tt)) ∙ pres1 (snd T.hom)))
          same (2 , _) (1 , _) _ _ c = Empty.rec
            (c (sym (pres· (snd T.hom) (2 , tt) (1 , tt)) ∙ pres1 (snd T.hom)))

      abstract
        equal : (a b c : fst G) → ¬ isInKer f a → ¬ isInKer f b → ¬ isInKer f c →
          fst f c ≡ fst f a · fst f b → fst f a ≡ fst f b
        equal a b c u v w e = sym pa ∙ same (fst ia) (fst ib)
          (λ h → u (sym pa ∙ h)) (λ h → v (sym pb ∙ h))
          (λ h → w (e ∙ sym (cong₂ _·_ pa pb) ∙ h)) ∙ pb
          where
          ia : Σ[ i ∈ Fin 3 ] T.map i ≡ fst f a
          ia = T.index a
          ib : Σ[ i ∈ Fin 3 ] T.map i ≡ fst f b
          ib = T.index b
          pa : T.map (fst ia) ≡ fst f a
          pa = snd ia
          pb : T.map (fst ib) ≡ fst f b
          pb = snd ib

-- The three degree placements have nonzero residues. Their pinch
-- relation forces both outside signs to oppose the middle one.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'-comm; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; IsGroupHom; isInKer)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StableStems.Vanishing using (fourth-stem)
open import StemSeven.TorsionTransfer using (module Torsion)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import MarkedSeventh using (seventh-stem)
open import HigherStems.ScalarComposition using (degree; target-degree)
open import HigherStems.SuspendedDegree using (suspended-source-degree)
open import HopfKernel.Brunerie using (module Critical)
open import TodaDegreeSum public using (H)
import TodaDegreeSum
import TodaCoset

read = Torsion.scale H (π'-comm 14 {A = S₊∙ 9}) 80

private
  module A = Critical 6
  module C = Chart 239 H (seventh-stem 0)
  module U = GroupStr (snd H)
  open IsGroupHom

  abstract
    triple : (x : fst H) → isInKer read (pos 3 ℤ[ H ]· x)
    triple x = sym (multiply H x 80 3) ∙ C.period x

    contract : {B : Group₀} (f : GroupHom B H) → isContr (fst B) →
      (x : fst B) → isInKer read (fst f x)
    contract f p x = cong (fst read) (cong (fst f) (isContr→isProp p x _)
      ∙ pres1 (snd f)) ∙ pres1 (snd read)

open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Homotopy.Group.Base using (π'∘∙Hom)
open import BetaOne as B using (α₁)
import ThirdEndpoints
import BetaResidue
import BetaLive
import BetaTriple
import ThirdMiddle
import ThirdAddition

private
  f = α₁ 4
  g = α₁ 7

open TodaDegreeSum.At f g public using (module L; module R; module M)

private
  module X = TodaCoset.For (degree 8 3) f g
  module Y = TodaCoset.For f (degree 11 3) g
  module Z = TodaCoset.For f g (degree 14 3)

  abstract
    suspended : (x : fst A.G) → fst X.post (fst A.E x) ≡ pos 3 ℤ[ H ]· fst A.E x
    suspended = ST.elim (λ _ → ST.isSetPathImplicit) (λ t → target-degree t 3)

    left : (x : fst H) → isInKer read (fst X.post x)
    left x = T.rec (U.is-set _ _) (λ { (t , p) → cong (fst read)
      (cong (fst X.post) (sym p) ∙ suspended t ∙ cong (pos 3 ℤ[ H ]·_) p) ∙ triple x })
      (A.suspension-onto x)

    pre : (x : fst H) → fst Z.pre x ≡ pos 3 ℤ[ H ]· x
    pre = ST.elim (λ _ → ST.isSetPathImplicit) (suspended-source-degree 14 3)

    right : (x : fst H) → isInKer read (fst Z.pre x)
    right x = cong (fst read) (pre x) ∙ triple x

  module P = X.Read read (contract X.pre (fourth-stem 3)) left
  module Q = Y.Read read (contract Y.pre (fourth-stem 3)) (contract Y.post (fourth-stem 6))
  module S = Z.Read read right (contract Z.post (fourth-stem 6))

  abstract
    post-three : (x : fst H) → fst X.post x ≡ pos 3 ℤ[ H ]· x
    post-three x = T.rec (U.is-set _ _) (λ { (t , p) →
      cong (fst X.post) (sym p) ∙ suspended t ∙ cong (pos 3 ℤ[ H ]·_) p })
      (A.suspension-onto x)

    left-live : (l : L.Candidate) → ¬ isInKer read (fst l)
    left-live l p = BetaLive.live (transport BetaResidue.zero (ThirdReverse.to-right z))
      where
      y : fst H
      y = fst (C.divide 79 3 refl (fst l) p)
      e : fst X.post y ≡ fst l
      e = post-three y ∙ snd (C.divide 79 3 refl (fst l) p)
      z : L.Member U.1g
      z = subst L.Member
        (cong₂ U._·_ (pres1 (snd X.pre))
          (cong (fst l U.·_) (presinv (snd X.post) y ∙ cong U.inv e) ∙ U.·InvR _)
          ∙ U.·IdL _) (X.translate l (1π' 13) (U.inv y))

    right-live : (r : R.Candidate) → ¬ isInKer read (fst r)
    right-live r p = BetaLive.live (BetaResidue.computes r ∙ p)

    order : (x : fst H) → pos 3 ℤ[ H ]· fst read x ≡ U.1g
    order x = sym (multiply H x 3 80) ∙ C.period x

    gen : (x : fst H) → Σ[ n ∈ ℕ ] pos n ℤ[ H ]· C.generator ≡ x
    gen x = fst (invEq (fst (seventh-stem 0)) x) , C.generates x

    front : ∣ degree 8 3 ∘∙ f ∣₂ ≡ 1π' 12
    front = cong (fst (π'∘∙Hom 11 (degree 8 3))) (sym (B.step 3))
      ∙ target-degree (α₁ 3) 3 ∙ cong (pos 3 ℤ[ ThirdEndpoints.Y.G ]·_) (B.step 3)
      ∙ B.three 4

    make-left : R.Candidate → T.∥ L.Candidate ∥₁
    make-left r = L.inhabited (Iso.fun ST.PathIdTrunc₀Iso front)
      (T.map (λ x → fst (fst x)) (snd r))

  module Signs = ThirdResidueSigns.At read C.generator gen (order C.generator)

  abstract
    matches : (l : L.Candidate) (r : R.Candidate) (m : M.Candidate) →
      fst read (fst m) ≡ U._·_ (fst read (fst l)) (fst read (fst r))
    matches l r m = T.rec (U.is-set _ _) (λ { (a , b , c , e) →
      Q.independent m c ∙ cong (fst read) e ∙ pres· (snd read) (fst a) (fst b)
      ∙ cong₂ U._·_ (P.independent a l) (S.independent b r) })
      (ThirdAddition.addition l r)

    equal : (l : L.Candidate) (r : R.Candidate) (m : M.Candidate) → fst read (fst l) ≡ fst read (fst r)
    equal l r m = Signs.equal _ _ _ (left-live l) (right-live r) (ThirdMiddle.live m) (matches l r m)

    cancel : (l : L.Candidate) (r : R.Candidate) (m : M.Candidate) →
      fst read (fst m) ≡ U._·_ (fst read (fst r)) (fst read (fst r))
    cancel l r m = matches l r m ∙ cong (U._· fst read (fst r)) (equal l r m)

    paired : (l : L.Candidate) (r : R.Candidate) (m : M.Candidate) →
      isInKer read (U._·_ (fst r) (fst m))
    paired l r m = pres· (snd read) (fst r) (fst m)
      ∙ cong (fst read (fst r) U.·_) (cancel l r m
         ∙ cong (fst read (fst r) U.·_) (sym (U.·IdR _))) ∙ order (fst r)

abstract
  post : (r : R.Candidate) (m : M.Candidate) → isInKer read (U._·_ (fst r) (fst m))
  post r m = T.rec (U.is-set _ _) (λ l → paired l r m) (make-left r)

  left-sum : (m : M.Candidate) (l : L.Candidate) → isInKer read (U._·_ (fst m) (fst l))
  left-sum m l = T.rec (U.is-set _ _) (λ r → cong (fst read) (π'-comm 14 {A = S₊∙ 9} (fst m) (fst l))
    ∙ pres· (snd read) (fst l) (fst m)
    ∙ cong₂ U._·_ (equal l r m) (cancel l r m ∙ cong (fst read (fst r) U.·_) (sym (U.·IdR _)))
    ∙ order (fst r)) BetaTriple.exists
