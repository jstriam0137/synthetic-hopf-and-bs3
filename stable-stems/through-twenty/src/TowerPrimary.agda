{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module TowerPrimary where

-- Finite binary towers. The terminal homomorphism has kernel of
-- bounded exponent and contains all sufficiently divisible elements
-- of the initial group. The two estimates work in every positive
-- homotopy degree where the doubling lift is available.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_) renaming (_·_ to _*_)
open import Cubical.Data.Fin.Base using (Fin; fzero)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using
  (GroupHom; GroupEquiv; isInIm; isInjective; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom; compGroupHom; idGroupHom)
open import StemThree.FiniteFamilyBound using
  (Bound; Labels; ImageBound; pair-label; pair-label-injective)
open import StemThree.GroupImageBound using (extension-from-lift)
open import BinaryTowerLES using (V; module Observation; module Op)
open import BinarySeparation using (Coordinates; Split)
open import TowerEstimate using (Tower; end; step; last; upper; EndsAt; at-end; Separated)
open import DyadicPowers using (dyadic; natural)
import ObservationExact
import LayerOrder
import DyadicSplitting
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open IsGroupHom

-- Reserve the label of the identity in the kernel. The remaining
-- coordinate labels now bound the entire image of the identity map.
abstract
  capacity : {n : ℕ} {C : Group₀} → Coordinates n C → Bound n (fst C)
  capacity {n} {C} c l f = count (c idGroupHom point (λ _ → refl))
    where
    point : Fin 1 → fst C
    point _ = Op.1g C
    count : Split {C} {C} n idGroupHom point → T.∥ Labels n f ∥₁
    count (r , v , p , (a , _) , b) = subst (λ m → T.∥ Labels m f ∥₁) p
      (T.map (λ { (e , h) → (λ i → pair-label (a fzero , e i)) ,
        λ i j q → h i j (cong snd (pair-label-injective q)) }) (b l f))

  count : {X : Pointed₀} {G : Group₀} (t : Tower X) (k : ℕ) →
    Op.Halves (V (2 + k) (last t)) →
    (f : GroupHom (V (2 + k) X) G) → Separated f → ImageBound (upper t k) (fst f)
  count end k h f d l u = T.∣ (λ _ → fzero) ,
    (λ i j _ → d idGroupHom h (u i) ∙ sym (d idGroupHom h (u j))) ∣₁
  count {X} (step P b o t) k h f d = extension-from-lift f (B.F.A→B (2 + k))
    (fst (B.proj (2 + k))) (λ l u → capacity (LayerOrder.At.bound P b (2 + k)) l
      (λ i → fst (B.F.A→B (2 + k)) (u i))) (B.F.Ker-A→B⊂Im-fib→A (2 + k))
    (count t k h (compGroupHom (B.proj (2 + k)) f)
      (λ j → d (compGroupHom j (B.proj (2 + k)))))
    where module B = Observation P b X o

  -- A proof at the named endpoint suffices. The intervening
  -- projections need only be evaluated for the numerical bound.
  count-at : {X Y : Pointed₀} {G : Group₀} (e : EndsAt X Y) (k : ℕ) →
    Op.Halves (V (2 + k) Y) →
    (f : GroupHom (V (2 + k) X) G) → Separated f → ImageBound (upper (fst e) k) (fst f)
  count-at e k h = count (fst e) k (at-end e (2 + k) h)

height : {X : Pointed₀} → Tower X → ℕ
height end = zero
height (step P b o t) = suc (height t)

down : {X : Pointed₀} (t : Tower X) (k : ℕ) → GroupHom (V k (last t)) (V k X)
down end k = idGroupHom
down {X} (step P b o t) k = compGroupHom (down t k) (Observation.proj P b X o k)

private
  shift : (A : Group₀) (n : ℕ) (x : fst A) →
    dyadic A n (Op.twice A x) ≡ dyadic A (suc n) x
  shift A zero x = refl
  shift A (suc n) x = cong (Op.twice A) (shift A n x)

abstract
  inject : {X : Pointed₀} (t : Tower X) (k : ℕ) →
    Op.Odd (V k (last t)) → isInjective (down t k)
  inject end k h x p = p
  inject {X} (step P b o t) k h x p = h x (inject t k h _
    (pres· (snd (down t k)) x x ∙ Observation.kernel P b X o k _ p))

  lift-power : {X : Pointed₀} (t : Tower X) (k : ℕ) (x : fst (V (suc k) X)) →
    isInIm (down t (suc k)) (dyadic (V (suc k) X) (height t) x)
  lift-power end k x = T.∣ x , refl ∣₁
  lift-power {X} (step P b o t) k x = T.rec T.squash₁ (λ { (y , p) →
    T.map (λ { (z , q) → z , cong (fst g) q ∙ natural g (height t) y
      ∙ cong (dyadic A (height t)) p ∙ shift A (height t) x }) (lift-power t k y) })
    (ObservationExact.At.doubled P b X o k x)
    where
    A : Group₀
    A = V (suc k) X
    g : GroupHom (V (suc k) (Observation.Y P b X o)) A
    g = Observation.proj P b X o (suc k)

-- Only the property of the initial group is needed after descent.
-- There is no need to choose a tower or name its projections globally.
Reduced : Group₀ → Type
Reduced A = (x : fst A) → Op.twice A x ≡ Op.1g A →
  ((k : ℕ) → T.∥ Σ[ y ∈ fst A ] dyadic A k y ≡ x ∥₁) → x ≡ Op.1g A

abstract
  reduced : {X : Pointed₀} (t : Tower X) (k : ℕ) →
    Op.Odd (V (suc k) (last t)) → Reduced (V (suc k) X)
  reduced {X} t k odd x h powers = T.rec (A.is-set _ _) (λ { (v , q) →
    T.rec (A.is-set _ _) (λ { (y , p) → sym (p ∙ q) ∙ cong (fst g)
      (odd y (inject t (suc k) odd _ (pres· (snd g) y y
        ∙ cong (Op.twice (V (suc k) X)) (p ∙ q) ∙ h))) ∙ pres1 (snd g) })
          (lift-power t k v) }) (powers (height t))
    where
    module A = GroupStr (snd (V (suc k) X))
    g : GroupHom (V (suc k) (last t)) (V (suc k) X)
    g = down t (suc k)

  -- The same endpoint convention works for the cancellation
  -- of elements of order two divisible by all powers of two.
  reduced-at : {X Y : Pointed₀} (e : EndsAt X Y) (k : ℕ) →
    Op.Odd (V (suc k) Y) → Reduced (V (suc k) X)
  reduced-at e k h = reduced (fst e) k
    (subst (λ Z → Op.Odd (V (suc k) Z)) (sym (snd e)) h)

  transport-reduced : {A B : Group₀} → GroupEquiv A B → Reduced B → Reduced A
  transport-reduced {A} {B} e h x p powers = sym (retEq (fst e) x)
    ∙ cong (invEq (fst e)) (h (fst g x)
      (sym (pres· (snd g) x x) ∙ cong (fst g) p ∙ pres1 (snd g))
      (λ k → T.map (λ { (v , q) → fst g v , sym (natural g k v) ∙ cong (fst g) q })
        (powers k)) ∙ sym (pres1 (snd g))) ∙ retEq (fst e) _
    where
    g : GroupHom A B
    g = GroupEquiv→GroupHom e

module At (W : AbGroup ℓ-zero) (r : ℕ) where
  open DyadicSplitting.For W r

  abstract
    cancel : Reduced G → Halves → Cancels
    cancel h d x im p = h x p λ k → T.map (λ { (v , q) → fst v , q })
      (Division.preimage d k x im)
