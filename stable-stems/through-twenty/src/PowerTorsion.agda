{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module PowerTorsion where

-- The full subgroup of elements annihilated by a power of p.
-- If p²-torsion is already killed by p it coincides with G[p].
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; _·_; _^_; ·-identityˡ; ·-identityʳ; ·-assoc; ·-comm)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv; GroupHom; isInIm)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; compGroupHom)
open import Cubical.Algebra.Group.Subgroup using (isSubgroup; Subgroup→Group; kerGroup≡)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (Comm; module Torsion; Inverse; inverse; compose)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (Period)
open import PrimeTransfer using (Reduced; module Powers)
open isSubgroup
open IsGroupHom

power-inverse : {m p : ℕ} → Inverse m p → (k : ℕ) → Inverse m (p ^ k)
power-inverse {m} v zero = inverse m 1 1 0 refl
power-inverse {m} {p} v (suc k) = compose {m = p} {n = p ^ k} v (power-inverse {m} {p} v k)

power-add : (p i j : ℕ) → p ^ (i + j) ≡ (p ^ i) · (p ^ j)
power-add p zero j = sym (·-identityˡ _)
power-add p (suc i) j = cong (p ·_) (power-add p i j) ∙ ·-assoc p (p ^ i) (p ^ j)

-- A uniform exponent for elements killed by some power of p.
-- Neither primality nor commutativity is needed for the two laws below.
ExponentBound : (p m : ℕ) (G : Group₀) → Type
ExponentBound p m G = (k : ℕ) (x : fst G) → Period (p ^ k) G x → Period m G x

abstract
  scale-add : (p i j : ℕ) (G : Group₀) (x : fst G) →
    pos (p ^ (i + j)) ℤ[ G ]· x ≡ pos (p ^ i) ℤ[ G ]· (pos (p ^ j) ℤ[ G ]· x)
  scale-add p i j G x = cong (λ n → pos n ℤ[ G ]· x) (power-add p i j)
    ∙ multiply G x (p ^ i) (p ^ j)

  -- If pⁿ kills all p-power torsion, it already kills each element
  -- whose pⁿ-multiple is itself killed by pⁿ.
  reduced-power : (p n : ℕ) (G : Group₀) → ExponentBound p (p ^ n) G → Reduced (p ^ n) G
  reduced-power p n G bound x t = bound (n + n) x (scale-add p n n G x ∙ t)

module At {G : Group₀} (c : Comm G) (p : ℕ) where
  private
    module A = GroupStr (snd G)
    module M = Torsion G c
    t : ℕ → fst G → fst G
    t n x = pos n ℤ[ G ]· x

  Primary : fst G → Type
  Primary x = T.∥ Σ[ k ∈ ℕ ] Period (p ^ k) G x ∥₁

  abstract
    lift-period : (x : fst G) (i j : ℕ) → Period (p ^ i) G (t (p ^ j) x) → Period (p ^ (i + j)) G x
    lift-period x i j a = scale-add p i j G x ∙ a

    torsion : (x : fst G) → Period p G x → Primary x
    torsion x h = T.∣ 1 , cong (λ n → t n x) (·-identityʳ p) ∙ h ∣₁

    identity : Primary A.1g
    identity = T.∣ 0 , A.·IdR _ ∣₁

  private
    together : (x y : fst G) (i j : ℕ) → Period (p ^ i) G x → Period (p ^ j) G y →
      Period (p ^ (i + j)) G (x A.· y)
    together x y i j a b = lift-period (x A.· y) i j
      (cong (t (p ^ i)) (pres· (snd (M.scale (p ^ j))) x y
        ∙ cong (t (p ^ j) x A.·_) b ∙ A.·IdR _)
        ∙ sym (homPresℤ· (M.scale (p ^ j)) x (pos (p ^ i)))
        ∙ cong (t (p ^ j)) a ∙ rUnitℤ· G (pos (p ^ j)))

    closed : isSubgroup G (λ x → Primary x , T.squash₁)
    id-closed closed = identity
    op-closed closed {x} {y} = T.map2 λ { (i , a) (j , b) → i + j , together x y i j a b }
    inv-closed closed {x} = T.map λ { (i , e) → i , presinv (snd (M.scale (p ^ i))) x
      ∙ cong A.inv e ∙ GroupTheory.inv1g G }

  group : Group₀
  group = Subgroup→Group G (_ , closed)
  include : GroupHom group G
  include = fst , makeIsGroupHom (λ _ _ → refl)

  chart : Reduced p G → GroupEquiv (M.group p) group
  chart h = isoToEquiv (iso (λ x → fst x , torsion (fst x) (snd x))
    (λ x → fst x , T.rec (A.is-set _ _) (λ { (k , e) → Powers.reduce p G h k (fst x) e }) (snd x))
    (λ _ → Σ≡Prop (λ _ → T.squash₁) refl)
    (λ _ → kerGroup≡ (M.scale p) refl)) , makeIsGroupHom (λ _ _ → Σ≡Prop (λ _ → T.squash₁) refl)

  -- A section on G[p] extends to a cover of the p-primary subgroup
  -- when it is the restriction of a homomorphism on the ambient group.
  module Cover {Y : Group₀} (f : GroupHom Y G) (s : GroupHom G Y)
    (starts : (x : fst G) → Period p G x → fst f (fst s x) ≡ x) where
    private
      a = compGroupHom s f
      module B = GroupStr (snd Y)

      abstract
        smaller : (x : fst G) (k : ℕ) → Period (p ^ suc k) G x →
          Period (p ^ k) G (A.inv (fst a x) A.· x)
        smaller x k h = pres· (snd (M.scale (p ^ k))) _ _
          ∙ cong (A._· t (p ^ k) x) (presinv (snd (M.scale (p ^ k))) (fst a x)
            ∙ cong A.inv (sym (homPresℤ· a x (pos (p ^ k))) ∙ starts (t (p ^ k) x)
            (sym (multiply G x p (p ^ k)) ∙ h)))
          ∙ A.·InvL _

      build : (k : ℕ) (x : fst G) → Period (p ^ k) G x → isInIm f x
      build zero x e = T.∣ B.1g , pres1 (snd f) ∙ sym e ∙ A.·IdR x ∣₁
      build (suc k) x e = T.map (λ { (y , h) → fst s x B.· y ,
        pres· (snd f) _ _ ∙ cong (fst a x A.·_) h ∙ A.·Assoc _ _ _
        ∙ cong (A._· x) (A.·InvR (fst a x)) ∙ A.·IdL x })
        (build k _ (smaller x k e))

    abstract
      hit : (x : fst G) → Primary x → isInIm f x
      hit x = T.rec T.squash₁ λ { (k , h) → build k x h }
