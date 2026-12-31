{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CubicRowConditions where

-- The two sources of ambiguity in the central square are
-- composites in stem seven. In the outside squares they are
-- composites with stem eight. The ternary projections kill both.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ; suc)
import Cubical.HITs.SetTruncation as ST

-- On spheres, a vanishing test on homotopy groups gives the fixed
-- track criterion. The moving version uses suspension surjectivity.
module TrackSphere where
  import Cubical.Foundations.HLevels
  open import Cubical.Foundations.GroupoidLaws using (cong-∙)
  open import Cubical.Foundations.Function using (_∘_; idfun)
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
  open import Cubical.HITs.Susp using (north; south; merid; suspFun; suspFun∙; toSuspPointed)
  import Cubical.HITs.PropositionalTruncation as T
  import Cubical.HITs.Truncation as Tr
  open import Cubical.Homotopy.Loopspace using (Ω)
  open import Cubical.Homotopy.Connected
  open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'∘∙Hom)
  open import Cubical.Algebra.Group.Morphisms using (isSurjective)
  open import SuspensionTracks
  open ST using (∣_∣₂)

  private
    variable X Y A : Pointed₀

  abstract
    free : (u : X →∙ A) → ∣ u ∣₂ ≡ ∣ const∙ X A ∣₂ → Null (fst u)
    free {A = A} u h = T.map (λ p → pt A , λ x i → fst (p i) x) (Iso.fun ST.PathIdTrunc₀Iso h)

    as-pointed : {D : Type₀} {d : D} → isConnected 2 D →
      (x : typ X → D) → T.∥ x (pt X) ≡ d ∥₁
    as-pointed {X = X} {d = d} c x = Tr.rec T.squash₁ (λ p → T.∣ p ∣₁)
      (fst (isConnectedPath 1 c (x (pt X)) d))

    fixed-test : (n : ℕ) (f : A →∙ Y) → isConnected 2 (typ A) → isConnected 3 (typ Y) →
      ((x : π' (suc (suc n)) A) → fst (π'∘∙Hom (suc n) f) x ≡ 1π' _) →
      Fixed (idfun (S₊ (suc n))) (fst f)
    fixed-test {A = A} n f c e h = fixed _ _ e λ z → T.rec T.squash₁ (λ p →
      subst Null (funExt λ { north → refl ; south → refl ; (merid x i) → refl })
        (free (f ∘∙ (z , p)) (h ∣ z , p ∣₂)))
      (as-pointed {X = S₊∙ (suc (suc n))} {d = pt A} c z)

    trivial : (n : ℕ) → isConnected 3 (typ A) → isContr (π' (suc (suc n)) A) →
      Fixed (idfun (S₊ (suc n))) (idfun (typ A))
    trivial {A = A} n c t = fixed-test n (idfun (typ A) , refl)
      (isConnectedSubtr 2 1 c) c (λ _ → isContr→isProp t _ _)

  module Raise (n : ℕ) (Z : Pointed₀) (d : Z →∙ Z)
    (q : S₊ (suc n) → S₊ (suc n)) where
    private
      σ = toSuspPointed Z
      R = fst (suspFun∙ (fst d))

    O = Ω (Cubical.HITs.Susp.Susp∙ (typ Z))
    D : Z →∙ O
    D = (cong R , refl) ∘∙ σ

    abstract
      natural : (z : typ Z) → fst D z ≡ fst σ (fst d z)
      natural z = cong-∙ R (merid z) (sym (merid (pt Z)))
        ∙ cong (merid (fst d z) ∙_) (cong (λ w → sym (merid w)) (snd d))

      moving-test : isConnected 3 (typ O) →
        isSurjective (π'∘∙Hom (suc n) σ) → Kills q (fst d) → Tracks q (fst D)
      moving-test co onto kill f g u v = moving q {north} R co killed
        (fst σ ∘ f) (fst σ ∘ g) (λ x → cong (fst σ) (u x)) (λ x → cong (fst σ) (v x))
        where
        show-null : (h : S₊∙ (suc (suc n)) →∙ O) (x : π' (suc (suc n)) Z) →
          fst (π'∘∙Hom (suc n) σ) x ≡ ∣ h ∣₂ → Null (cong R ∘ fst h ∘ suspFun q)
        show-null h = ST.elim (λ _ → isProp→isSet
          (Cubical.Foundations.HLevels.isPropΠ λ _ → T.squash₁)) λ z p →
          T.rec T.squash₁ (λ e → T.map
            (λ { (a , t) → fst σ a , λ y → cong (cong R) (λ i → fst (e (~ i)) (suspFun q y))
              ∙ natural (fst z (suspFun q y)) ∙ cong (fst σ) (t y) }) (kill (fst z)))
            (Iso.fun ST.PathIdTrunc₀Iso p)

        killed : Kills q (λ (r : typ O) → cong R r)
        killed h = T.rec T.squash₁ (λ p → T.rec T.squash₁
          (λ { (x , e) → show-null (h , p) x e }) (onto ∣ h , p ∣₂))
          (as-pointed {X = S₊∙ (suc (suc n))} {d = pt O} (isConnectedSubtr 2 1 co) h)

open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Sn using (sphereConnected)
open import Cubical.HITs.Susp using (suspFun∙)
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (1π'; π'∘∙Hom)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim; ℤGroup/_)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StableStems.Range using (module Stem)
open import HigherStems.HopfPrimary using (ν; σ)
open import HigherStems.ScalarComposition using (degree; source-degree; pinchMultiple-class)
open import SuspendedClasses using (normalize)
open import SuspensionComposition using (S; iterate; module Post)
open import StemSeven.Cyclic120 using (module Chart)
open import MarkedSeventh using (seventh-stem; seventh-stem-at-one)
open import VanishingClient using (fourth)
open import StablePrecomposition using (module StableRight)
open import ThreeByThree using (send; Period)
open TrackSphere using (trivial)
open import CubicRowGeometry
open import BetaOne as B using (α₁)
import FourteenSeventhProducts as Seven
import EighthClassification as Eight
import MarkedNullHopf as Null
import MooreIncidence as M
open ST using (∣_∣₂)
open IsGroupHom

private
  F = ℤGroup/ 2
  bit : (x : fst F) → pos 2 ℤ[ F ]· x ≡ GroupStr.1g (snd F)
  bit = ℤ/2-elim {A = λ x → pos 2 ℤ[ F ]· x ≡ GroupStr.1g (snd F)} refl refl

  abstract
    eight : (k : ℕ) (x : fst (Stem.G 8 k)) → Period 2 (Stem.G 8 k) x
    eight k x = let e = Eight.eighth-stem k ; u = invEq (fst e) x in
      cong (pos 2 ℤ[ Stem.G 8 k ]·_) (sym (secEq (fst e) x))
      ∙ send {n = 2} (GroupEquiv→GroupHom e) u (≡-× (bit (fst u)) (bit (snd u)))

    coprime : (G : Group₀) (x : fst G) → Period 2 G x → Period 3 G x → x ≡ GroupStr.1g (snd G)
    coprime G x a b = sym (·IdR x) ∙ cong (x ·_) (sym a) ∙ b
      where open GroupStr (snd G)

  module U₇ = Chart 239 (Stem.G 7 7) (seventh-stem 7)
  module V₇ = Chart 239 (Stem.G 7 10) (seventh-stem 10)
  by-k = StableRight.precompose 3 18 k (S 15)
  by-q = StableRight.precompose 3 21 q (S 18)

  abstract
    Uk₀ : isInKer by-k U₇.generator
    Uk₀ = cong (fst by-k) (seventh-stem-at-one 7)
      ∙ cong (fst (π'∘∙Hom 25 (σ 7))) (B.α₁-class 18)
      ∙ homPresℤ· (π'∘∙Hom 25 (σ 7)) ∣ ν 18 ∣₂ (pos 16)
      ∙ cong (pos 16 ℤ[ Stem.G 10 4 ]·_)
        (sym (Post.natural 21 18 11 (σ 3) 4 ∣ ν 14 ∣₂)
          ∙ cong (fst (iterate 21 11 4)) Null.full ∙ pres1 (snd (iterate 21 11 4)))
      ∙ rUnitℤ· (Stem.G 10 4) (pos 16)

    Vq₀ : isInKer by-q V₇.generator
    Vq₀ = cong (fst by-q) (seventh-stem-at-one 10)
      ∙ cong (fst (π'∘∙Hom 28 (σ 10))) (B.α₁-class 21)
      ∙ homPresℤ· (π'∘∙Hom 28 (σ 10)) ∣ ν 21 ∣₂ (pos 16)
      ∙ cong (pos 16 ℤ[ Stem.G 10 7 ]·_)
        (sym (Post.natural 21 18 11 (σ 3) 7 ∣ ν 14 ∣₂)
          ∙ cong (fst (iterate 21 11 7)) Null.full ∙ pres1 (snd (iterate 21 11 7)))
      ∙ rUnitℤ· (Stem.G 10 7) (pos 16)

    Uk₁ : (x : fst (Stem.G 7 7)) → isInKer by-k x
    Uk₁ x = let i = pos (fst (invEq (fst (seventh-stem 7)) x)) in
      cong (fst by-k) (sym (U₇.generates x)) ∙ homPresℤ· by-k U₇.generator i
        ∙ cong (i ℤ[ Stem.G 10 4 ]·_) Uk₀ ∙ rUnitℤ· (Stem.G 10 4) i

    Vq₁ : (x : fst (Stem.G 7 10)) → isInKer by-q x
    Vq₁ x = let i = pos (fst (invEq (fst (seventh-stem 10)) x)) in
      cong (fst by-q) (sym (V₇.generates x)) ∙ homPresℤ· by-q V₇.generator i
        ∙ cong (i ℤ[ Stem.G 10 7 ]·_) Vq₀ ∙ rUnitℤ· (Stem.G 10 7) i

    before-k : (z : fst (Stem.G 8 6)) → isInKer (StableRight.precompose 3 19 (suspFun∙ (fst k)) (S 15)) z
    before-k = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
      coprime (Stem.G 11 3) ∣ u ∘∙ suspFun∙ (fst k) ∣₂
        (send {n = 2} (StableRight.precompose 3 19 (suspFun∙ (fst k)) (S 15)) ∣ u ∣₂ (eight 6 _))
        (send {n = 3} (π'∘∙Hom 26 u) ∣ suspFun∙ (fst k) ∣₂
          (cong (pos 3 ℤ[ Stem.G 3 19 ]·_) (cong ∣_∣₂ (normalize 25 k))
            ∙ send {n = 3} (suspMapπ'Hom 25) ∣ k ∣₂ (B.three 18)))

    after-g : (z : fst (Stem.G 8 12)) → isInKer (π'∘∙Hom 29 g) z
    after-g = ST.elim (λ _ → ST.isSetPathImplicit) λ u → coprime (Stem.G 11 6) ∣ g ∘∙ u ∣₂
      (send {n = 2} (π'∘∙Hom 29 g) ∣ u ∣₂ (eight 12 _))
      (send {n = 3} (StableRight.precompose 8 12 u (S 18)) ∣ g ∣₂ (B.three 14))

open import Cubical.Homotopy.Group.Base using (π'-comm)
open import StemSeven.TorsionTransfer using (module Torsion)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)

module Apply (s : Scalar) (x : Period 3 (Stem.G 7 7) ∣ For.U s ∣₂)
  (z : Period 3 (Stem.G 7 13) ∣ For.W s ∣₂) where
  open For s
  open Test.Conditions
  private
    module A₀ = Torsion (Stem.G 7 7) (π'-comm 21 {A = S 15}) 3
    module C = Torsion (Stem.G 7 13) (π'-comm 27 {A = S 21}) 3
    abstract
      y : Period 3 (Stem.G 7 7) ∣ L ∣₂
      y = presinv (snd A₀.scale) ∣ U ∣₂ ∙ cong (GroupStr.inv (snd (Stem.G 7 7))) x
        ∙ GroupTheory.inv1g (Stem.G 7 7)
      w : Period 3 (Stem.G 7 13) ∣ R ∣₂
      w = presinv (snd C.scale) ∣ W ∣₂ ∙ cong (GroupStr.inv (snd (Stem.G 7 13))) z
        ∙ GroupTheory.inv1g (Stem.G 7 13)

  abstract
    complete : Test.Conditions
    ca complete = isConnectedSubtr 3 14 (sphereConnected 16)
    cb complete = isConnectedSubtr 3 17 (sphereConnected 19)
    cc complete = isConnectedSubtr 3 20 (sphereConnected 22)
    cn complete = isConnectedSubtr 3 21 (sphereConnected 23)
    df complete = M.Action.scale 14 17 (11 , refl) {3} d
      (pos 3 , refl , sym (pinchMultiple-class 15 3 (idfun∙ _))) ∣ f ∣₂ ∙ B.three 11
    ge complete = source-degree 21 3 g ∙ B.three 14
    hk complete = M.Action.scale 21 24 (18 , refl) {3} h
      (pos 3 , refl , sym (pinchMultiple-class 22 3 (idfun∙ _))) ∣ k ∣₂ ∙ B.three 18
    qp complete = source-degree 28 3 q ∙ B.three 21
    Uk complete = Uk₁ ∣ U ∣₂
    Vq complete = Vq₁ ∣ V ∣₂
    dU complete = M.Action.scale 14 21 (7 , refl) {3} d
      (pos 3 , refl , sym (pinchMultiple-class 15 3 (idfun∙ _))) ∣ U ∣₂ ∙ x
    Wp complete = source-degree 28 3 W ∙ z
    Lh complete = source-degree 22 3 L ∙ y
    Uh complete = source-degree 22 3 U ∙ x
    eW complete = M.Action.scale 20 27 (13 , refl) {3} e
      (pos 3 , refl , sym (pinchMultiple-class 21 3 (idfun∙ _))) ∣ W ∣₂ ∙ z
    eR complete = M.Action.scale 20 27 (13 , refl) {3} e
      (pos 3 , refl , sym (pinchMultiple-class 21 3 (idfun∙ _))) ∣ R ∣₂ ∙ w
    low₁ complete = trivial {A = S 15} 18 (isConnectedSubtr 3 14 (sphereConnected 16)) (fourth 10)
    low₂ complete = trivial {A = S 18} 21 (isConnectedSubtr 3 17 (sphereConnected 19)) (fourth 13)
    high₁ complete = trivial {A = S 22} 25 (isConnectedSubtr 3 21 (sphereConnected 23)) (fourth 17)
    high₂ complete = trivial {A = S 25} 28 (isConnectedSubtr 3 24 (sphereConnected 26)) (fourth 20)
    right₁ complete = before-k
    left₂ complete = after-g
    before complete = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
      coprime Seven.Stable ∣ u ∘∙ suspFun∙ (fst W) ∣₂ (Seven.product u ∣ suspFun∙ (fst W) ∣₂)
        (send {n = 3} (π'∘∙Hom 29 u) ∣ suspFun∙ (fst W) ∣₂
          (cong (pos 3 ℤ[ Stem.G 7 14 ]·_) (cong ∣_∣₂ (normalize 28 W))
            ∙ send {n = 3} (suspMapπ'Hom 28) ∣ W ∣₂ z))
    after complete = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
      coprime Seven.Stable ∣ U ∘∙ u ∣₂ (Seven.product U ∣ u ∣₂)
        (send {n = 3} (StableRight.precompose 7 14 u (S 15)) ∣ U ∣₂ x)
