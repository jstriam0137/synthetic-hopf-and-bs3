{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}

module SyntheticGeometry.BS3.Octahedral.BinaryCoverRecognition where

-- Binary octahedral recognition from the actual double-cover data.
-- The homomorphism is constructed by the checked triangle rewriting
-- proof, then shown bijective using the two-element quotient kernel.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (_⊎_; inl; inr)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import SyntheticGeometry.BS3.Octahedral.BinaryOctahedral as B
import SyntheticGeometry.BS3.Octahedral.Rotations as R
import SyntheticGeometry.BS3.Octahedral.TriangleRotationLifts as T
import SyntheticGeometry.BS3.Octahedral.TriangleRewriting as W
import SyntheticGeometry.BS3.Octahedral.BinaryTriangleDetection as D
import SyntheticGeometry.BS3.Octahedral.CentralDoubleCover as C

module Conjugation {ℓ : Level} (G : Group ℓ) where
  private
    module K = GroupStr (G .snd)
    infixl 7 _*_
    _*_ = K._·_

  conjugate : G .fst → G .fst → G .fst
  conjugate s x = (s * x) * K.inv s

  product : (s x y : G .fst) → conjugate s (x * y) ≡ conjugate s x * conjugate s y
  product s x y = sym
    (cong (conjugate s x *_) (sym (K.·Assoc s y (K.inv s)))
      ∙ K.·Assoc (conjugate s x) s (y * K.inv s)
      ∙ cong (_* (y * K.inv s))
          (sym (K.·Assoc (s * x) (K.inv s) s)
            ∙ cong ((s * x) *_) (K.·InvL s) ∙ K.·IdR (s * x))
      ∙ K.·Assoc (s * x) y (K.inv s)
      ∙ cong (_* K.inv s) (sym (K.·Assoc s x y)))

  hom : G .fst → GroupHom G G
  hom s = conjugate s , makeIsGroupHom (product s)

module Recognition {ℓ : Level} {G : Group ℓ}
  (q : GroupHom G R.rotation-group)
  (onto : (r : R.Rotation) → PT.∥ fiber (q .fst) r ∥₁)
  (z : G .fst) (zker : q .fst z ≡ R.identity)
  (nontrivial : z ≡ GroupStr.1g (G .snd) → Empty.⊥)
  (zz : GroupStr._·_ (G .snd) z z ≡ GroupStr.1g (G .snd))
  (kernel : (k : G .fst) → q .fst k ≡ R.identity
    → PT.∥ (k ≡ GroupStr.1g (G .snd)) ⊎ (k ≡ z) ∥₁)
  (a b : G .fst) (qa : q .fst a ≡ T.quarter) (qb : q .fst b ≡ T.edge)
  (a4 : GroupStr._·_ (G .snd) (GroupStr._·_ (G .snd) a a) (GroupStr._·_ (G .snd) a a) ≡ z)
  (b2 : GroupStr._·_ (G .snd) b b ≡ z) where
  private
    module K = GroupStr (G .snd)
    module Q = IsGroupHom (q .snd)
    module Cover = C.Cover q z zker nontrivial zz kernel
      using (central-commutes; square-independent; compare-lifts; cube-lift)
    module Conj = Conjugation G using (conjugate; product; hom)
    infixl 7 _*_
    _*_ = K._·_
    unit = K.1g

  Answer : Type ℓ
  Answer = Σ[ e ∈ GroupIso B.binary-octahedral-group G ]
    ((g : B.Form) → q .fst (Iso.fun (e .fst) g) ≡ R.quotient g)

  module Chosen (c s : G .fst)
    (qc : q .fst c ≡ T.third) (qs : q .fst s ≡ T.conjugator)
    (c3 : (c * c) * c ≡ unit) where
    private
      v = Conj.conjugate s b

      same : q .fst v ≡ q .fst (a * c)
      same = Q.pres· (s * b) (K.inv s)
        ∙ cong₂ R.compose (Q.pres· s b) (Q.presinv s)
        ∙ cong₂ (λ s b → R.compose (R.compose s b) (R.inverse s)) qs qb
        ∙ T.conjugate-edge
        ∙ sym (cong₂ R.compose qa qc) ∙ sym (Q.pres· a c)

      conjugate-central : Conj.conjugate s z ≡ z
      conjugate-central = cong (_* K.inv s) (Cover.central-commutes s)
        ∙ sym (K.·Assoc z s (K.inv s)) ∙ cong (z *_) (K.·InvR s) ∙ K.·IdR z

      ac2 : (a * c) * (a * c) ≡ z
      ac2 = sym (Cover.square-independent v (a * c) same)
        ∙ sym (Conj.product s b b) ∙ cong (Conj.conjugate s) b2 ∙ conjugate-central

      module Triangle = W.Words.Relations {G = G} a c z a4 c3 ac2 zz
        (sym (Cover.central-commutes a)) (sym (Cover.central-commutes c))
        using (binary-triangle-hom; binary-triangle-turn; binary-triangle-cycle; binary-triangle-central)

    hom : GroupHom B.binary-octahedral-group G
    hom = Triangle.binary-triangle-hom

    over : (g : B.Form) → q .fst (hom .fst g) ≡ R.quotient g
    over = D.homs-on-generators (compGroupHom hom q) R.quotient-hom
      (cong (q .fst) Triangle.binary-triangle-turn ∙ qa)
      (cong (q .fst) Triangle.binary-triangle-cycle ∙ qc)

    injective : isInjective hom
    injective g zero = choose (D.kernel g
      (sym (over g) ∙ cong (q .fst) zero ∙ Q.pres1))
      where
      choose : (g ≡ B.identity) ⊎ (g ≡ B.minus-one) → g ≡ B.identity
      choose (inl p) = p
      choose (inr p) = Empty.rec (nontrivial
        (sym Triangle.binary-triangle-central ∙ cong (hom .fst) (sym p) ∙ zero))

    surjective : isSurjective hom
    surjective y = PT.map choose (Cover.compare-lifts y (hom .fst u) (sym e))
      where
      u = R.lift-rotation (q .fst y)
      e = over u ∙ R.quotient-section (q .fst y)
      choose : (y ≡ hom .fst u) ⊎ (y ≡ z * hom .fst u)
        → fiber (hom .fst) y
      choose (inl p) = u , sym p
      choose (inr p) = B.multiply B.minus-one u ,
        (IsGroupHom.pres· (hom .snd) B.minus-one u
          ∙ cong (_* hom .fst u) Triangle.binary-triangle-central ∙ sym p)

    coordinate : Answer
    coordinate = BijectionIso→GroupIso (bijIso hom injective surjective) , over

  recognition : PT.∥ Answer ∥₁
  recognition = PT.rec2 PT.squash₁ choose (onto T.third) (onto T.conjugator)
    where
    choose : fiber (q .fst) T.third → fiber (q .fst) T.conjugator → PT.∥ Answer ∥₁
    choose (x , qx) (s , qs) = PT.map
      (λ { (c , qc , c3) → Chosen.coordinate c s (qc ∙ qx) qs c3 })
      (Cover.cube-lift x (cong (λ t → R.compose (R.compose t t) t) qx ∙ T.third-order))
