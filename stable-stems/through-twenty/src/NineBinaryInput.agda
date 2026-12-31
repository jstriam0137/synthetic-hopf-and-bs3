{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineBinaryInput where

-- The two cosets of the double suspension are represented by zero
-- and σ₉². Its eighth multiple is controlled by one value on S⁷.

open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_; ≡-×)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms
open import StemThree.FiniteFamilyBound

private module TwoCosetBound where
  -- A cyclic summand whose double falls into the other summand
  -- contributes at most two cosets, independently of its order.
  open import Cubical.Foundations.Prelude
  open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
  open IsGroupHom

  module At {G A D : Group₀} (f : GroupHom D G) (a : fst D) (i : GroupHom A G)
    (d : fst A) (doubled : pos 2 ℤ[ G ]· fst f a ≡ fst i d) where
    private module B = GroupStr (snd G)
    private module X = GroupStr (snd A)
    s = fst f a

    classify : Fin 2 → fst A → fst G
    classify (0 , _) x = fst i x
    classify (1 , _) x = s B.· fst i x
    classify (2 , ()) x
    abstract
      step : (n : ℕ) (x : fst A) →
        Σ[ r ∈ Fin 2 ] Σ[ y ∈ fst A ] classify r y ≡ fst f (pos n ℤ[ D ]· a) B.· fst i x
      step zero x = (0 , tt) , x , sym (cong (B._· fst i x) (pres1 (snd f)) ∙ B.·IdL _)
      step (suc n) x with step n x
      ... | (0 , _) , y , t = (1 , tt) , y , cong (s B.·_) t
        ∙ B.·Assoc _ _ _ ∙ cong (B._· fst i x) (sym (pres· (snd f) a (pos n ℤ[ D ]· a)))
      ... | (1 , _) , y , t = (0 , tt) , d X.· y ,
        pres· (snd i) d y ∙ cong₂ B._·_ (sym doubled ∙ cong (s B.·_) (B.·IdR _)) refl
        ∙ sym (B.·Assoc _ _ _) ∙ cong (s B.·_) t
        ∙ B.·Assoc _ _ _ ∙ cong (B._· fst i x) (sym (pres· (snd f) a (pos n ℤ[ D ]· a)))
      ... | (2 , ()) , _ , _

    module Via {V : Type₀} (g : V → fst A)
      (normalize : (x : fst A) → Σ[ v ∈ V ] fst i (g v) ≡ fst i x) where
      read : Fin 2 × V → fst G
      read (r , v) = classify r (g v)

      abstract
        cover : (z : fst D) (n : ℕ) → pos n ℤ[ D ]· a ≡ z → (x : fst A)
          → Σ[ w ∈ Fin 2 × V ] read w ≡ fst f z B.· fst i x
        cover z n c x = let r , y , t = step n x
                            v , p = normalize y
          in (r , v) , move r v y p ∙ t ∙ cong (B._· fst i x) (cong (fst f) c)
          where
          move : (r : Fin 2) (v : V) (y : fst A) → fst i (g v) ≡ fst i y →
            classify r (g v) ≡ classify r y
          move (0 , _) v y p = p
          move (1 , _) v y p = cong (s B.·_) p
          move (2 , ()) _ _ _

        small : (n : ℕ) → Bound n V → ((x : fst G) → T.∥ Σ[ v ∈ Fin 2 × V ] read v ≡ x ∥₁)
          → Bound (2 Cubical.Data.Nat.· n) (fst G)
        small n bound onto = surjection-bound read onto
          (λ l f → T.map (λ { (v , t) → (λ i → pair-label {2} {n} (fst (f i) , v i)) ,
            λ i j r → ≡-× (cong fst (pair-label-injective {2} {n} r)) (t i j (cong snd (pair-label-injective {2} {n} r))) })
            (bound l (λ i → snd (f i))))

open import Cubical.Foundations.Prelude hiding (transport)
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; distrℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (module Torsion; inverse)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (Period)
open import FourteenthSixDescent using (A₇)
open import FourteenthOctonion using (post; module C)
open import FourteenthDescent using (A₈; A₉; E₈)
open import FourteenOctonionKernel using (E²; E₇; doubled; module X)
open import StableStems.SeventhRange using () renaming (projection to σ)
open import MarkedSeventh using (seventh-stem)
open import BS3OctonionicProjection using (projection; spherical)
open import UnstableClient using (fourteen-seven)
open import SevenLiftClass using (σ′)
open import FourteenthHopfAxis using (axis)
import FourteenOctonionKernel as K
import DeltaWhitehead
import OctonionicSquare as O
import OctonionicSplitting as Oct
import StemSeven.EtaPre as Pre
import StemSeven.NormalForm as Form
import StemSeven.Projection
import StemSeven.Client as Seven
open IsGroupHom

module Eight = Torsion A₇ (π'-comm 19 {A = S₊∙ 7}) 8
Binary = Eight.group
include : GroupHom Binary A₇
include = fst , makeIsGroupHom (λ _ _ → refl)
up = compGroupHom include E²
private
  module A = GroupStr (snd A₇)
  module B = GroupStr (snd A₉)
  module N = Form.On projection spherical using (half-to-square)
  e = fst (Oct.splitting 20)
  f = compGroupHom post E₈
  module C₂ = TwoCosetBound.At f C.generator E² X.bottom doubled using (module Via)

abstract
  injective : isInjective up
  injective (v , t) p = kerGroup≡ Eight.scale (sym (snd (inverse 8 3 3 1 refl) A₇ v t)
    ∙ cong (pos 3 ℤ[ A₇ ]·_) (K.kernel v p) ∙ rUnitℤ· A₇ (pos 3))

module At (exponent : (x : fst A₇) → Period 24 A₇ x)
  (killed : (x : fst A₇) → Period 3 A₇ x → isInKer E² x) where
  abstract
    fourth : (x : fst A₇) → fst E² (pos 4 ℤ[ A₇ ]· x) ≡ fst E² (pos 12 ℤ[ A₇ ]· x)
    fourth x = sym (B.·IdR _) ∙ cong (fst E² (pos 4 ℤ[ A₇ ]· x) B.·_)
      (sym (killed _ (sym (multiply A₇ x 3 8) ∙ exponent x)))
      ∙ sym (pres· (snd E²) _ _) ∙ cong (fst E²) (sym (distrℤ· A₇ x (pos 4) (pos 8)))

    correction : pos 12 ℤ[ A₇ ]· X.bottom ≡ pos 12 ℤ[ A₇ ]· axis
    correction = D.read O.δ (fst (invEq (fst fourteen-seven) O.δ)) (K.U.generates O.δ)
      (λ h → Seven.On.no-half projection spherical (N.half-to-square h))
      where
      y : GroupHom StemSeven.Projection.D₇ A₇
      y = compGroupHom (Pre.With.At.by (σ 4) (S₊∙ 7))
        (Torsion.scale A₇ (π'-comm 19 {A = S₊∙ 7}) 12)
      module D = O.OddImage (π'-comm 12 {A = S₊∙ 7}) σ′ y
        (sym (multiply A₇ axis 2 12) ∙ exponent axis)

    normalize : (x : fst A₇) → Σ[ v ∈ fst Binary ] fst up v ≡ fst E² x
    normalize x = (pos 9 ℤ[ A₇ ]· x , sym (multiply A₇ x 8 9) ∙ multiply A₇ x 3 24 ∙ cong (pos 3 ℤ[ A₇ ]·_) (exponent x) ∙ rUnitℤ· A₇ (pos 3)) ,
      pres· (snd E²) x (pos 8 ℤ[ A₇ ]· x)
      ∙ cong (fst E² x B.·_) (killed _ (sym (multiply A₇ x 3 8) ∙ exponent x)) ∙ B.·IdR _

  module V = C₂.Via {fst Binary} fst normalize
  abstract
    cover : (z : fst A₈) → Σ[ w ∈ Fin 2 × fst Binary ] V.read w ≡ fst E₈ z
    cover z = let a , b = invEq e z
                  v , t = V.cover a (fst (invEq (fst (seventh-stem 6)) a)) (C.generates a) b
      in v , t ∙ sym (pres· (snd E₈) (fst post a) (fst E₇ b))
        ∙ cong (fst E₈) (sym (Oct.formula 20 a b) ∙ secEq e z)

    small : Bound 32 (fst Binary) → Bound 64 (fst A₉)
    small p = V.small 32 p
      (λ x → T.map (λ { (z , p) → fst (cover z) , snd (cover z) ∙ p }) (DeltaWhitehead.eight x))
