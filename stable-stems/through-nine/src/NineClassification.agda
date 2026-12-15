{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineClassification where

module Shear where
  -- For a binary triple replace (x,y,z) by (x+y,y,z). The same
  -- change of coordinates serves in both directions.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Isomorphism using (iso)
  open import Cubical.Data.Unit using (tt)
  open import Cubical.Data.Sigma using (≡-×)
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
  open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; GroupIso→GroupEquiv)
  open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_; ℤ/2-elim)
  open import Cubical.Algebra.Group.DirProd using (DirProd)

  private
    F = ℤGroup/ 2
    P = DirProd F (DirProd F F)
    module C = GroupStr (snd F)
    module G = GroupStr (snd P)
    open C renaming (_·_ to _+_)

    twice : (x : fst F) → x + x ≡ 1g
    twice = ℤ/2-elim {A = λ x → x + x ≡ 1g} refl refl

    comm : (x y : fst F) → x + y ≡ y + x
    comm = ℤ/2-elim {A = λ x → (y : fst F) → x + y ≡ y + x}
      (λ y → ·IdL y ∙ sym (·IdR y))
      (ℤ/2-elim {A = λ y → (1 , tt) + y ≡ y + (1 , tt)} refl refl)

    swap : (a b c d : fst F) → (a + c) + (b + d) ≡ (a + b) + (c + d)
    swap a b c d = sym (·Assoc a c (b + d))
      ∙ cong (a +_) (·Assoc c b d ∙ cong (_+ d) (comm c b) ∙ sym (·Assoc b c d))
      ∙ ·Assoc a b (c + d)

  shear : fst P → fst P
  shear (x , y , z) = (x + y) , y , z

  back : (v : fst P) → shear (shear v) ≡ v
  back (x , y , z) = ≡-× (sym (·Assoc x y y) ∙ cong (x +_) (twice y) ∙ ·IdR x) refl

  change : GroupEquiv P P
  change = GroupIso→GroupEquiv (iso shear shear back back ,
    makeIsGroupHom λ { (a , b , _) (c , d , _) → ≡-× (swap a b c d) refl })

  reduce : fst (DirProd F P) → fst P
  reduce (t , x , y , z) = (x + y) , (y + t) , z

  even : (v : fst P) → shear (reduce (1g , v)) ≡ v
  even (x , y , z) = cong shear (≡-× refl (≡-× (·IdR y) refl)) ∙ back (x , y , z)

  odd : (v : fst P) → shear (reduce ((1 , tt) , v)) ≡ v G.· ((1 , tt) , (1 , tt) , 1g)
  odd (x , y , z) = ≡-× (·Assoc (x + y) y (1 , tt)
    ∙ cong (_+ (1 , tt)) (cong fst (back (x , y , z)))) (≡-× refl (sym (·IdR z)))

module Basis where
  -- A common basis on every stable sphere and every sufficiently long
  -- section of the sphere spectrum. The first two marks are products.
  -- The last mark is the eightfold suspension of the supplied μ₃.
  open import Cubical.Foundations.Prelude
  open import Cubical.Data.Nat.Base using (ℕ)
  import Cubical.HITs.PropositionalTruncation as T
  import Cubical.HITs.SetTruncation as S
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv)
  open import Cubical.Foundations.Pointed using (_∘∙_)
  open import StableStems.Range using (module Stem)
  open import StableStems.SeventhRange using (projection)
  open import SpectrumCharts using (G; from-base)
  open SpectrumCharts.Products using (image)
  open import MuClassification using (Candidate; exists)
  open import SplitKernel using (a₁; a₂; a₃)
  open import SixClassification using (P)
  open Shear using (change)
  open import SuspensionComposition using (iterate)
  open import NineQuotient using (at-eleven; survived)
  open import NineProducts using (by-η; sum; quaternion)
  import HopfLiftDesuspension
  import NineSpectrum
  import EighthClassification as Eight
  import LowProducts as L

  private
    module A = GroupStr (snd (Stem.G 9 0))
    open IsGroupHom

  stable : Candidate → GroupEquiv P (Stem.G 9 0)
  stable c = compGroupEquiv change (at-eleven c)

  μ : Candidate → fst (Stem.G 9 0)
  μ c = fst (iterate 11 2 8) S.∣ Candidate.μ₃ c ∣₂

  abstract
    first : (c : Candidate) → fst (fst (stable c)) a₁ ≡ fst by-η Eight.ν̄
    first = quaternion

    second : (c : Candidate) → fst (fst (stable c)) a₂ ≡ fst by-η Eight.ση
    second c = pres· (snd (at-eleven c)) a₁ a₂
      ∙ cong (x A.·_) (sum c) ∙ A.·Assoc x x _ ∙ cong (A._· fst by-η Eight.ση)
        (sym (pres· (snd (at-eleven c)) a₁ a₁) ∙ pres1 (snd (at-eleven c))) ∙ A.·IdL _
      where
      x : fst (Stem.G 9 0)
      x = fst (fst (at-eleven c)) a₁

    third : (c : Candidate) → fst (fst (stable c)) a₃ ≡ μ c
    third c = survived c a₃ ∙ NineProducts.Complex.mu c

  ninth-stem : Candidate → (k : ℕ) → GroupEquiv P (Stem.G 9 k)
  ninth-stem c k = compGroupEquiv (stable c) (Stem.stabilize 9 k)

  spectrum : Candidate → (k : ℕ) → GroupEquiv P (G 9 k)
  spectrum c k = compGroupEquiv (stable c) (from-base 9 k)

  abstract
    classified : (k : ℕ) → T.∥ GroupEquiv P (Stem.G 9 k) ∥₁
    classified k = T.map (λ c → ninth-stem c k) exists

    in-spectrum : (k : ℕ) → T.∥ GroupEquiv P (G 9 k) ∥₁
    in-spectrum k = T.map (λ c → spectrum c k) exists

    cube : (c : Candidate) → fst (fst (spectrum c 0)) a₁ ≡ NineSpectrum.ν³
    cube c = cong (image 9 0) (survived c a₁) ∙ NineProducts.Quaternionic.spectrum c

    sigma : (c : Candidate) → fst (fst (spectrum c 0)) a₂ ≡ NineSpectrum.σ·η²
    sigma c = cong (image 9 0) (second c)
      ∙ cong (image 9 0) (cong (S.map (_∘∙ L.η 16))
          (cong S.∣_∣₂ (HopfLiftDesuspension.suspend-composite-at 16 17 (projection 1) (L.η 14)))
        ∙ cong S.∣_∣₂ (Cubical.Foundations.Pointed.∘∙-assoc (projection 2) (L.η 15) (L.η 16)))

    moore : (c : Candidate) → fst (fst (spectrum c 0)) a₃ ≡ image 9 0 (μ c)
    moore c = cong (image 9 0) (third c)

    natural : (c : Candidate) (k : ℕ) (v : fst P) →
      fst (fst (spectrum c k)) v ≡ image 9 k (fst (fst (stable c)) v)
    natural c k v = refl

module Coordinates where
  -- Source order on S⁹ is (Eση², E⁵q, E⁶b, E⁶μ₃). The target on
  -- S¹¹ uses (ν³, ση², E⁸μ₃), and S¹⁰ adds the Whitehead square first.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Equiv using (invEq; retEq; secEq; _≃_)
  open import Cubical.Data.Unit using (tt)
  open import Cubical.Data.Int.Base using (ℤ; pos)
  open import Cubical.Data.Sigma using (≡-×)
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.DirProd using (DirProd)
  open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
  open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; idGroupEquiv; GroupEquivDirProd)
  import Cubical.HITs.PropositionalTruncation as T
  open import MuClassification using (C₂; Candidate; exists)
  open import SixClassification using (P)
  open import HopfCoordinates using (at-nine; V)
  open import NineKernel using (wη; stable; E₉; E₁₀)
  open import NineQuotient using (at-eleven; survived; discarded)
  open Shear public using (reduce)
  import NineWhitehead as White
  import NineProducts as Product
  import TenImage
  import CriticalEleven

  lost : fst V
  lost = (1 , tt) , (1 , tt) , (1 , tt) , (0 , tt)

  private
    module B = GroupStr (snd P)
    open IsGroupHom

    abstract
      tail : (c : Candidate) → snd (invEq (fst (at-nine c)) wη) ≡ snd lost
      tail c = sym (B.·IdL v) ∙ sym (retEq e (B.1g B.· v))
        ∙ cong (invEq e) (sym (discarded c B.1g) ∙ Product.octonion c ∙ sym (Basis.second c))
        ∙ retEq e (snd lost)
        where
        v : fst P
        v = snd (invEq (fst (at-nine c)) wη)
        e : fst P ≃ fst TenImage.B
        e = fst (at-eleven c)

  abstract
    coordinates : (c : Candidate) → invEq (fst (at-nine c)) wη ≡ lost
    coordinates c = ≡-× (White.odd c) (tail c)

    whitehead-eta : (c : Candidate) → fst (fst (at-nine c)) lost ≡ wη
    whitehead-eta c = cong (fst (fst (at-nine c))) (sym (coordinates c)) ∙ secEq (fst (at-nine c)) wη

    -- On all sixteen inputs the twofold suspension computes
    -- (t,x,y,z) ↦ (x + y, y + t, z).
    double : (c : Candidate) (v : fst V) →
      fst stable (fst (fst (at-nine c)) v) ≡ fst (fst (Basis.stable c)) (reduce v)
    double c (i , v) = ℤ/2-elim {A = λ b →
        fst stable (fst (fst (at-nine c)) (b , v)) ≡ fst (fst (Basis.stable c)) (reduce (b , v))}
      (sym (survived c v) ∙ cong (fst (fst (at-eleven c))) (sym (Shear.even v)))
      (discarded c v ∙ cong (fst (fst (at-eleven c)))
        (cong (v B.·_) (tail c) ∙ sym (Shear.odd v))) i

  U = DirProd ℤGroup P

  at-ten : Candidate → GroupEquiv U TenImage.A
  at-ten c = compGroupEquiv (GroupEquivDirProd idGroupEquiv (Basis.stable c)) TenImage.Oriented.equivalence

  abstract
    nineteen-ten : T.∥ GroupEquiv U TenImage.A ∥₁
    nineteen-ten = T.map at-ten exists

    square : (c : Candidate) → fst (fst (at-ten c)) (pos 1 , B.1g) ≡ CriticalEleven.Ten.square
    square c = cong (λ x → fst (fst TenImage.Oriented.equivalence) (pos 1 , x))
      (pres1 (snd (Basis.stable c))) ∙ TenImage.Oriented.square

    suspend-nine : (c : Candidate) (v : fst V) →
      fst E₉ (fst (fst (at-nine c)) v) ≡ fst (fst (at-ten c)) (pos 0 , reduce v)
    suspend-nine c v = sym (TenImage.Oriented.torsion (fst (fst (at-nine c)) v))
      ∙ cong (λ x → fst (fst TenImage.Oriented.equivalence) (pos 0 , x)) (double c v)

    suspend-ten : (c : Candidate) (k : ℤ) (x : fst P) →
      fst E₁₀ (fst (fst (at-ten c)) (k , x)) ≡ fst (fst (Basis.stable c)) x
    suspend-ten c k x = TenImage.Oriented.projection k (fst (fst (Basis.stable c)) x)

open Basis public
