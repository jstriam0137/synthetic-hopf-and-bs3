{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeR43Section where

-- A section for both primary parts on G. Its representatives
-- simplify the degree-60 row by actual paths on the comparison fibre.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Algebra.AbGroup.Base
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import SuspendedProjectiveClass using (K)
open import AdamsTerms using (H)

private module ProbeProductInduction where
  -- In the range of the primitive splitting, build data separately on
  -- three factors. Only the equations between classes are truncated.
  open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
  open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM; isConnectedEM)
  open import Cubical.Homotopy.Connected using (isConnectedSubtr)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
  open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
  open import Cubical.Data.Nat using (ℕ; _+_)
  open import Cubical.Data.Nat.Order using (_≤_)
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙)
  open import TowerProbe using (P; G; p; v; r)
  open import ProbeComparisonProduct using (module Split; _∧c_)
  import ProbeComparisonRange as Range
  open IsGroupHom

  module In (n : ℕ) (bound : 2 + n ≤ 82) where
    private
      module A = Split n bound {K 51} {K 48} (isConnectedSubtr 42 10 (isConnectedEM 51))
        (isConnectedSubtr 42 7 (isConnectedEM 48))
      module D = Split n bound {P} {A.D} (isConnectedSubtr 42 4 (Range.pair 43))
        (isConnectedSubtr 42 10 (isConnectedEM 51) ∧c isConnectedSubtr 42 7 (isConnectedEM 48))
      module B = AbGroupStr (snd (H G n))
      abstract
        compose : {X : Pointed₀} (a : A.D →∙ X) (b : G →∙ X) →
          ((z : typ G) → fst a (fst D.q z) ≡ fst b z) → (x : fst (H X n)) →
          coHomFun∙ n D.q (coHomFun∙ n a x) ≡ coHomFun∙ n b x
        compose a b e = ST.elim (λ _ → ST.isSetPathImplicit) λ g → cong ∣_∣₂
          (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} n) (funExt λ z → cong (fst g) (e z)))

        right : (z : fst (H A.D n)) → coHomFun∙ n D.q z ≡
          coHomFun∙ n v (coHomFun∙ n A.l z) B.+ coHomFun∙ n r (coHomFun∙ n A.r z)
        right z = cong (coHomFun∙ n D.q) (A.combine z) ∙ pres· (snd (coHomHom∙ n D.q)) _ _
          ∙ cong₂ B._+_ (compose A.p v (λ _ → refl) (coHomFun∙ n A.l z))
                          (compose A.q r (λ _ → refl) (coHomFun∙ n A.r z))

    abstract
      induce : (F : fst (H G n) → Type) (plus : (x y : fst (H G n)) → F x → F y → F (x B.+ y))
        (a : (x : fst (H P n)) → F (coHomFun∙ n p x))
        (b : (x : fst (H (K 51) n)) → F (coHomFun∙ n v x))
        (c : (x : fst (H (K 48) n)) → F (coHomFun∙ n r x)) →
        (x : fst (H G n)) → F x
      induce F plus a b c x = subst F (sym (D.combine x)) (plus _ _ (a (coHomFun∙ n D.l x))
        (subst F (sym (right z)) (plus _ _ (b (coHomFun∙ n A.l z)) (c (coHomFun∙ n A.r z)))))
        where
        z : fst (H A.D n)
        z = coHomFun∙ n D.r x

private module ProjectiveR43 where
  -- Pick the projective representative before measuring the path.
  open import Cubical.Homotopy.EilenbergMacLane.Base using (0ₖ)
  open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (rUnitₖ; assocₖ; commₖ)
  open import HopfInvariantOne.SteenrodSource.SqExtended using (Sq⁺; Sq⁺-additive; Sq⁺-zero)
  open import PointwiseAdem using (E; add)
  open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
  open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
  open import Cubical.Algebra.Group.MorphismProperties using (trivGroupHom)
  open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
  open import Cubical.Data.Bool using (false; true)
  open import Cubical.Data.Unit using (tt)
  open import Cubical.Data.Nat using (ℕ)
  open import Cubical.Data.Sigma using (_×_)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙)
  open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
  open import R43Fold using (scale)
  open IsGroupHom

  open import TowerProbeBase using (P; B)
  open import R43PrimaryWords using (left; closed)
  import Cubical.HITs.SetTruncation as ST
  import EvenProjectiveSection
  import SuspendedEvenSection

  private
    module A = SuspendedEvenSection.Over B 8

  abstract
    section : (x : fst (H P 53)) → Σ[ a ∈ (P →∙ K 53) ]
      (∣ a ∣₂ ≡ x) × ((p : typ P) → left (fst a p) ≡ 0ₖ 60)
    section x = fst h , fst (snd h) , λ p →
      closed (fst (fst h) p) (λ i → fst (snd (snd h) 1 tt i) p) ∙ λ i → fst (snd (snd h) 7 tt i) p
      where
      h : A.Mark 43 x
      h = A.section 43 (λ u → EvenProjectiveSection.pair 4 (ST.map fst u)) x

private module R43PrimarySections where
  -- Closure of the two kinds of primary representatives under
  -- addition, with their actual pointwise comparison to the axis.
  open import Cubical.Homotopy.EilenbergMacLane.Base using (0ₖ)
  open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (rUnitₖ; assocₖ; commₖ)
  open import HopfInvariantOne.SteenrodSource.SqExtended using (Sq⁺; Sq⁺-additive; Sq⁺-zero)
  open import PointwiseAdem using (E; add)
  open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
  open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
  open import Cubical.Algebra.Group.MorphismProperties using (trivGroupHom)
  open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
  open import Cubical.Data.Bool using (false; true)
  open import Cubical.Data.Unit using (tt)
  open import Cubical.Data.Nat using (ℕ)
  open import Cubical.Data.Sigma using (_×_)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙)
  open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
  open import R43Fold using (scale)
  open IsGroupHom

  open import R43PrimaryWords
  open import R43SecondarySquare using (row)
  import MarkedRepresentative

  private
    A : E 53 → E 60
    A x = Sq⁺ 56 4 (Sq⁺ 54 2 (Sq⁺ 53 1 x))
    B = Sq⁺ 53 7
    infixr 22 _+_
    _+_ = add 60
    abstract
      swap : (a b c d : E 60) → (a + b) + (c + d) ≡ (a + c) + (b + d)
      swap a b c d = assocₖ 60 _ _ _ ∙ cong (λ z → z + d) (sym (assocₖ 60 _ _ _)
        ∙ cong (a +_) (commₖ 60 b c) ∙ assocₖ 60 _ _ _) ∙ sym (assocₖ 60 _ _ _)

      linear₁ : (x v : E 53) → left (add 53 x v) ≡ left x + left v
      linear₁ x v = cong₂ _+_
        (cong (Sq⁺ 56 4) (cong (Sq⁺ 54 2) (Sq⁺-additive 53 1 x v)
          ∙ Sq⁺-additive 54 2 (Sq⁺ 53 1 x) (Sq⁺ 53 1 v))
          ∙ Sq⁺-additive 56 4 (Sq⁺ 54 2 (Sq⁺ 53 1 x)) (Sq⁺ 54 2 (Sq⁺ 53 1 v)))
        (Sq⁺-additive 53 7 x v) ∙ swap (A x) (A v) (B x) (B v)

      linear₂ : (x v : E 54) → right (add 54 x v) ≡ right x + right v
      linear₂ x v = cong (Sq⁺ 55 5) (Sq⁺-additive 54 1 x v)
        ∙ Sq⁺-additive 55 5 (Sq⁺ 54 1 x) (Sq⁺ 54 1 v)

      zero₁ : left (0ₖ 53) ≡ 0ₖ 60
      zero₁ = closed _ (Sq⁺-zero 53 1) ∙ Sq⁺-zero 53 7
      zero₂ : right (0ₖ 54) ≡ 0ₖ 60
      zero₂ = cong (Sq⁺ 55 5) (Sq⁺-zero 54 1) ∙ Sq⁺-zero 55 5

  module Over {W G : Pointed₀} (f : W →∙ G)
      (signal : AbGroupHom (H G 53) Scalars) (axis : typ W → E 60) where
    module A₁ = MarkedRepresentative.Along f 53 60 left zero₁ linear₁ signal axis
    module A₂ = MarkedRepresentative.Along f 54 60 right zero₂ linear₂ trivGroupHom axis

    abstract
      primary : (x : fst (H G 53)) (y : fst (H G 54)) (g : A₁.Mark x) (h : A₂.Mark y)
        (w : typ W) → row (fst (fst g) (fst f w)) (fst (fst h) (fst f w)) ≡
          scale 60 (axis w) (fst signal x)
      primary x y g h w = separate _ _ ∙ cong₂ _+_ (snd (snd g) w) (snd (snd h) w)
        ∙ rUnitₖ 60 _

private module R43SmallData where
  -- Explicit specializations of finite word induction for the four
  -- homogeneous coefficient groups in the middle two degrees.
  open import Cubical.Data.List.Base using ([]; _∷_)
  open import Cubical.Data.Unit using (tt)
  open import HopfInvariantOne.Geometry.SteenrodConnecting using (Sq⁺∙)
  open import SteenrodCoefficient using (module Window)
  import SteenrodDataInduction

  module Degree53From51 where
    module A = Window 50 2
    module D = SteenrodDataInduction.In 50 2 (48 , refl) ((tt , refl , refl) , tt)
    module F = AbGroupStr (snd (H (K 51) 53))
    module For (P : fst (H (K 51) 53) → Type) (z : P F.0g)
        (plus : (x y : fst (H (K 51) 53)) → P x → P y → P (x F.+ y)) where
      module L = D.For P z plus
      abstract
        induce : P ∣ (Sq⁺∙ 51 2 ∘∙ (idfun∙ (K 51))) ∣₂ →
          (x : fst (H (K 51) 53)) → P x
        induce a2 = L.induce
          (subst P (sym (sym (A.on-point (2 ∷ []) refl) ∙ transportRefl ∣ (Sq⁺∙ 51 2 ∘∙ (idfun∙ (K 51))) ∣₂)) a2 , tt)

  module Degree54From51 where
    module A = Window 50 3
    module D = SteenrodDataInduction.In 50 3 (47 , refl) ((tt , refl , refl) , (tt , refl , refl) , tt)
    module F = AbGroupStr (snd (H (K 51) 54))
    module For (P : fst (H (K 51) 54) → Type) (z : P F.0g)
        (plus : (x y : fst (H (K 51) 54)) → P x → P y → P (x F.+ y)) where
      module L = D.For P z plus
      abstract
        induce : P ∣ (Sq⁺∙ 52 2 ∘∙ (Sq⁺∙ 51 1 ∘∙ (idfun∙ (K 51)))) ∣₂ →
          P ∣ (Sq⁺∙ 51 3 ∘∙ (idfun∙ (K 51))) ∣₂ →
          (x : fst (H (K 51) 54)) → P x
        induce a21 a3 = L.induce
          (subst P (sym (sym (A.on-point (2 ∷ 1 ∷ []) refl) ∙ transportRefl ∣ (Sq⁺∙ 52 2 ∘∙ (Sq⁺∙ 51 1 ∘∙ (idfun∙ (K 51)))) ∣₂)) a21 ,
           subst P (sym (sym (A.on-point (3 ∷ []) refl) ∙ transportRefl ∣ (Sq⁺∙ 51 3 ∘∙ (idfun∙ (K 51))) ∣₂)) a3 , tt)

  module Degree53From48 where
    module A = Window 47 5
    module D = SteenrodDataInduction.In 47 5 (42 , refl) ((tt , refl , refl) , (tt , refl , refl) , tt)
    module F = AbGroupStr (snd (H (K 48) 53))
    module For (P : fst (H (K 48) 53) → Type) (z : P F.0g)
        (plus : (x y : fst (H (K 48) 53)) → P x → P y → P (x F.+ y)) where
      module L = D.For P z plus
      abstract
        induce : P ∣ (Sq⁺∙ 49 4 ∘∙ (Sq⁺∙ 48 1 ∘∙ (idfun∙ (K 48)))) ∣₂ →
          P ∣ (Sq⁺∙ 48 5 ∘∙ (idfun∙ (K 48))) ∣₂ →
          (x : fst (H (K 48) 53)) → P x
        induce a41 a5 = L.induce
          (subst P (sym (sym (A.on-point (4 ∷ 1 ∷ []) refl) ∙ transportRefl ∣ (Sq⁺∙ 49 4 ∘∙ (Sq⁺∙ 48 1 ∘∙ (idfun∙ (K 48)))) ∣₂)) a41 ,
           subst P (sym (sym (A.on-point (5 ∷ []) refl) ∙ transportRefl ∣ (Sq⁺∙ 48 5 ∘∙ (idfun∙ (K 48))) ∣₂)) a5 , tt)

  module Degree54From48 where
    module A = Window 47 6
    module D = SteenrodDataInduction.In 47 6 (41 , refl) ((tt , refl , refl) , (tt , refl , refl) , (tt , refl , refl) , tt)
    module F = AbGroupStr (snd (H (K 48) 54))
    module For (P : fst (H (K 48) 54) → Type) (z : P F.0g)
        (plus : (x y : fst (H (K 48) 54)) → P x → P y → P (x F.+ y)) where
      module L = D.For P z plus
      abstract
        induce : P ∣ (Sq⁺∙ 50 4 ∘∙ (Sq⁺∙ 48 2 ∘∙ (idfun∙ (K 48)))) ∣₂ →
          P ∣ (Sq⁺∙ 49 5 ∘∙ (Sq⁺∙ 48 1 ∘∙ (idfun∙ (K 48)))) ∣₂ →
          P ∣ (Sq⁺∙ 48 6 ∘∙ (idfun∙ (K 48))) ∣₂ →
          (x : fst (H (K 48) 54)) → P x
        induce a42 a51 a6 = L.induce
          (subst P (sym (sym (A.on-point (4 ∷ 2 ∷ []) refl) ∙ transportRefl ∣ (Sq⁺∙ 50 4 ∘∙ (Sq⁺∙ 48 2 ∘∙ (idfun∙ (K 48)))) ∣₂)) a42 ,
           subst P (sym (sym (A.on-point (5 ∷ 1 ∷ []) refl) ∙ transportRefl ∣ (Sq⁺∙ 49 5 ∘∙ (Sq⁺∙ 48 1 ∘∙ (idfun∙ (K 48)))) ∣₂)) a51 ,
           subst P (sym (sym (A.on-point (6 ∷ []) refl) ∙ transportRefl ∣ (Sq⁺∙ 48 6 ∘∙ (idfun∙ (K 48))) ∣₂)) a6 , tt)

open import Cubical.Homotopy.EilenbergMacLane.Base using (0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (rUnitₖ; assocₖ; commₖ)
open import HopfInvariantOne.SteenrodSource.SqExtended using (Sq⁺; Sq⁺-additive; Sq⁺-zero)
open import PointwiseAdem using (E; add)
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (trivGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Data.Bool using (false; true)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open import R43Fold using (scale)
open IsGroupHom

open import HopfInvariantOne.Geometry.SteenrodConnecting using (Sq⁺∙)
open import TowerProbe using (G; P; p; r; v)
open import ProbeWideMark using (W)
open import ProbeR43Primary using (source; axis; R; V; v₂; r₅; r₄₂)
open import ProbeR43Signal using (signal; live; bottom; projective)
open import R43PrimaryWords
open import R43SecondarySquare using (row)
module Sections = R43PrimarySections
module Small = R43SmallData
module Product = ProbeProductInduction

import TowerProbeLines

private module A = Sections.Over source signal axis
open A using (module A₁; module A₂)
private
  module V₁ = A₁.From v
  module V₂ = A₂.From v
  module R₁ = A₁.From r
  module R₂ = A₂.From r
  module P₂ = A₂.From p

  abstract
    first-p : (x : fst (H P 53)) → A₁.Mark (coHomFun∙ 53 p x)
    first-p x = A₁.give (fst h ∘∙ p) (cong (coHomFun∙ 53 p) (fst (snd h)))
      false (projective x) (λ w → snd (snd h) (fst p (fst source w)))
      where
      h : Σ[ a ∈ (P →∙ K 53) ] (∣ a ∣₂ ≡ x) × ((z : typ P) → left (fst a z) ≡ 0ₖ 60)
      h = ProjectiveR43.section x

    first-v : (x : fst (H (K 51) 53)) → V₁.P x
    first-v = Small.Degree53From51.For.induce V₁.P V₁.start V₁.plus
      (A₁.give (Sq⁺∙ 51 2 ∘∙ v) e true (cong (fst signal) (sym e) ∙ live) v₂)
      where
      e : ∣ Sq⁺∙ 51 2 ∘∙ v ∣₂ ≡ coHomFun∙ 53 v ∣ Sq⁺∙ 51 2 ∘∙ idfun∙ (K 51) ∣₂
      e = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 53) refl)

    first-r : (x : fst (H (K 48) 53)) → R₁.P x
    first-r = Small.Degree53From48.For.induce R₁.P R₁.start R₁.plus
      (A₁.give ((Sq⁺∙ 49 4 ∘∙ (Sq⁺∙ 48 1 ∘∙ idfun∙ _)) ∘∙ r) refl false (bottom ∣ Sq⁺∙ 49 4 ∘∙ (Sq⁺∙ 48 1 ∘∙ idfun∙ (K 48)) ∣₂)
        (λ w → left₄₁ (R w)))
      (A₁.give ((Sq⁺∙ 48 5 ∘∙ idfun∙ _) ∘∙ r) refl false (bottom ∣ Sq⁺∙ 48 5 ∘∙ idfun∙ (K 48) ∣₂) r₅)

    second-p : (x : fst (H P 54)) → P₂.P x
    second-p x = subst P₂.P (sym (TowerProbeLines.gap54 x)) P₂.start

    second-v : (x : fst (H (K 51) 54)) → V₂.P x
    second-v = Small.Degree54From51.For.induce V₂.P V₂.start V₂.plus
      (A₂.give ((Sq⁺∙ 52 2 ∘∙ (Sq⁺∙ 51 1 ∘∙ idfun∙ _)) ∘∙ v) refl false refl
        (λ w → right₂₁ (V w)))
      (A₂.give ((Sq⁺∙ 51 3 ∘∙ idfun∙ _) ∘∙ v) refl false refl (λ w → right₃ (V w)))

    second-r : (x : fst (H (K 48) 54)) → R₂.P x
    second-r = Small.Degree54From48.For.induce R₂.P R₂.start R₂.plus
      (A₂.give ((Sq⁺∙ 50 4 ∘∙ (Sq⁺∙ 48 2 ∘∙ idfun∙ _)) ∘∙ r) refl false refl r₄₂)
      (A₂.give ((Sq⁺∙ 49 5 ∘∙ (Sq⁺∙ 48 1 ∘∙ idfun∙ _)) ∘∙ r) refl false refl
        (λ w → right₅₁ (R w)))
      (A₂.give ((Sq⁺∙ 48 6 ∘∙ idfun∙ _) ∘∙ r) refl false refl (λ w → right₆ (R w)))

abstract
  first : (x : fst (H G 53)) → A₁.Mark x
  first = Product.In.induce 53 (27 , refl) A₁.Mark A₁.sum first-p first-v first-r
  second : (y : fst (H G 54)) → A₂.Mark y
  second = Product.In.induce 54 (26 , refl) A₂.Mark A₂.sum second-p second-v second-r

  formula : (x : fst (H G 53)) (y : fst (H G 54)) (w : typ W) →
    row (fst (fst (first x)) (fst source w)) (fst (fst (second y)) (fst source w)) ≡
      scale 60 (axis w) (fst signal x)
  formula x y = A.primary x y (first x) (second y)
