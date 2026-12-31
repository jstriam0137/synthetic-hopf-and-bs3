{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixteenDetector where

-- For a chosen stable chart, retain the Hopf parity as one coordinate.
-- The other coordinate detects the unique nonzero class coming from S¹³.

open import Cubical.Foundations.Prelude
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms

private module PlaneDetector where
  -- Convert an order-two image in an arbitrary group to a binary
  -- coordinate. A specified chart of the source plane then supplies a
  -- complementary coordinate, without any further choice of lifts.
  open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
  open import Cubical.Data.Sum as Sum using (_⊎_)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.Data.Fin.Base using (fzero≠fone)
  open import Cubical.Data.Sigma using (_×_; ≡-×)
  open import Cubical.Relation.Nullary using (¬_)
  import Cubical.Data.Empty as Empty
  open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
  open import Cubical.Algebra.Group.MorphismProperties
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
  open import StemThree.CyclicPower using (module Generated)
  open import PlaneComplement using (Plane; Bit; zero; one; both)
  import PlaneComplement
  import ParityAndQuotient
  open IsGroupHom

  module At {A B : Group₀} (d : GroupHom A B) (b : fst B)
    (live : ¬ (b ≡ GroupStr.1g (snd B)))
    (period : pos 2 ℤ[ B ]· b ≡ GroupStr.1g (snd B))
    (cases : (x : fst A) → isInKer d x ⊎ (fst d x ≡ b))
    (hit : T.∥ Σ[ x ∈ fst A ] fst d x ≡ b ∥₁) where
    private
      module G = GroupStr (snd A)
      module H = GroupStr (snd B)
      module U = GroupStr (snd Bit)
      module P = GroupStr (snd Plane)

    include : GroupHom Bit B
    include = Generated.hom B b 1 period

    private
      abstract
        point : fst include one ≡ b
        point = H.·IdR b

        inject : isInjective include
        inject i p = Sum.rec (λ z → z) (λ q → Empty.rec
          (live (sym point ∙ cong (fst include) (sym q) ∙ p))) (both i)

        mono : isMono include
        mono = isInjective→isMono include inject

        choose : (x : fst A) → Σ[ i ∈ fst Bit ] fst include i ≡ fst d x
        choose x = Sum.rec (λ p → zero , pres1 (snd include) ∙ sym p)
          (λ q → one , point ∙ sym q) (cases x)

    bit : GroupHom A Bit
    fst bit x = fst (choose x)
    snd bit = makeIsGroupHom λ x y → mono (snd (choose _) ∙ pres· (snd d) x y
      ∙ cong₂ H._·_ (sym (snd (choose x))) (sym (snd (choose y)))
      ∙ sym (pres· (snd include) _ _))

    abstract
      reads : (x : fst A) → fst include (fst bit x) ≡ fst d x
      reads x = snd (choose x)

      even : (x : fst A) → isInKer d x → isInKer bit x
      even x z = inject _ (reads x ∙ z)

      odd : (x : fst A) → fst d x ≡ b → fst bit x ≡ one
      odd x z = mono (reads x ∙ z ∙ sym point)

      onto : isSurjective bit
      onto i = Sum.rec (λ p → T.∣ G.1g , pres1 (snd bit) ∙ sym p ∣₁)
        (λ p → T.map (λ { (v , q) → v , odd v q ∙ sym p }) hit) (both i)

    module With (e : GroupEquiv Plane A) where
      private
        d′ = compGroupHom (GroupEquiv→GroupHom e) d

        abstract
          nonzero : ¬ ((v : fst Plane) → isInKer d′ v)
          nonzero k = T.rec Empty.isProp⊥ (λ { (x , q) → live (sym q
            ∙ cong (fst d) (sym (secEq (fst e) x)) ∙ k (invEq (fst e) x)) }) hit

        module C = PlaneComplement.At d′ b live nonzero (λ v → cases (fst (fst e) v))
        open C.Data C.result using (coord; detect; correct)

      detector : GroupHom A Bit
      detector = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv e)) coord

      abstract
        joint : (x : fst A) → isInKer d x → isInKer detector x → x ≡ G.1g
        joint x z r = sym (secEq (fst e) x) ∙ cong (fst (fst e))
          (detect _ (cong (fst d) (secEq (fst e) x) ∙ z) r) ∙ pres1 (snd e)

        detects : (x : fst A) → isInKer d x → ¬ (x ≡ G.1g) → fst detector x ≡ one
        detects x z n = Sum.rec (λ r → Empty.rec (n (joint x z r))) (λ r → r)
          (both (fst detector x))

      private
        v = fst (correct P.1g)
        abstract
          witness : T.∥ Σ[ x ∈ fst A ] isInKer bit x × (¬ isInKer detector x) ∥₁
          witness = T.∣ fst (fst e) v , even _
            (fst (snd (correct P.1g)) ∙ pres1 (snd d′)) ,
            (λ z → fzero≠fone {k = 0} (sym z ∙ cong (fst coord) (retEq (fst e) v)
              ∙ snd (snd (correct P.1g)))) ∣₁

          low : (x : fst A) → isInKer bit x → isInKer detector x → x ≡ G.1g
          low x z = joint x (sym (reads x) ∙ cong (fst include) z ∙ pres1 (snd include))

        module Q = ParityAndQuotient.At bit detector one both onto low witness

      chart : GroupEquiv A Plane
      chart = Q.equiv
      basis : GroupEquiv Plane A
      basis = invGroupEquiv chart
      transverse = fst (fst basis) (zero , one)

      abstract
        coordinates : (x : fst A) → fst (fst chart) x ≡ (fst detector x , fst bit x)
        coordinates x = refl

        separate : (x y : fst A) → fst d x ≡ fst d y → fst detector x ≡ fst detector y → x ≡ y
        separate x y p q = sym (retEq (fst chart) x) ∙ cong (invEq (fst chart))
          (≡-× q (mono (reads x ∙ p ∙ sym (reads y)))) ∙ retEq (fst chart) y

        kernel : (x : fst A) → isInKer d x → ¬ (x ≡ G.1g) → fst (fst basis) (one , zero) ≡ x
        kernel x z n = cong (invEq (fst chart)) (sym (≡-× (detects x z n) (even x z)))
          ∙ retEq (fst chart) x

        outside : fst d transverse ≡ b
        outside = sym (reads transverse) ∙ cong (fst include)
          (cong snd (secEq (fst chart) (zero , one))) ∙ point

        normalized : isInKer detector transverse
        normalized = cong fst (secEq (fst chart) (zero , one))

open import Cubical.Data.Sum as Sum using (_⊎_; isProp⊎)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import PlaneComplement using (Plane; Bit; one; zero)
open import SixteenUpperParity using (Stable)
open import SixteenRimDouble using (H₁₄; module J)
open import SixteenRimCorrection using (b; live; period; cases)
open import SixteenRimParity using (parity; triangle; hit)
open import SixteenThroughTwelve using (onward)
open import SixteenCanonicalLine using (y; nonzero; even)

private
  module H = GroupStr (snd J.Z)
  abstract
    split : (x : fst Stable) → isInKer parity x ⊎ (fst parity x ≡ b)
    split x = T.rec (isProp⊎ (H.is-set _ _) (H.is-set _ _) (λ r q → live (sym q ∙ r)))
      (λ { (v , p) → let z = cong (fst parity) (sym p) ∙ triangle v in
        Sum.map (z ∙_) (z ∙_) (cases (fst H₁₄ v)) }) (onward x)

module D = PlaneDetector.At parity b live period split hit
open D public using (bit; include; reads; odd; onto)

module At (e : GroupEquiv Plane Stable) where
  module C = D.With e
  open C public using (detector; joint; separate; chart; basis; coordinates; transverse; outside; normalized)

  abstract
    detects : fst detector y ≡ one
    detects = C.detects y even nonzero

    axis : fst (fst basis) (one , zero) ≡ y
    axis = C.kernel y even nonzero

    transverse-axis : fst (fst basis) (zero , one) ≡ transverse
    transverse-axis = refl
