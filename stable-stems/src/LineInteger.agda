{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=120 #-}
module LineInteger where

-- An arbitrary integral coordinate suffices for the obstruction.
-- In a cyclic group, the coordinate of u times h is the coordinate
-- of h times u, without choosing an orientation for either class.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Foundations.GroupoidLaws using (rCancel; rUnit)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Int using (ℤ; pos; negsuc; abs; -_; ·Comm; -DistLR·)
open import Cubical.HITs.Sn using (S₊; S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·-negsuc; ℤ·≡·)
open import CrossPower using (power)
open import LineLiftRange using (Extend)
import LineAdjunction

private
  adjust : ℤ → ℤ → ℤ
  adjust (pos _) t = t
  adjust (negsuc _) t = - t

  swap : (s t : ℤ) → adjust s t ℤ[ ℤGroup ]· s ≡ pos (abs s) ℤ[ ℤGroup ]· t
  swap (pos m) t = sym (ℤ·≡· t (pos m)) ∙ ·Comm t (pos m) ∙ ℤ·≡· (pos m) t
  swap (negsuc m) t = sym (ℤ·≡· (- t) (negsuc m)) ∙ sym (-DistLR· t (pos (suc m)))
    ∙ ·Comm t (pos (suc m)) ∙ ℤ·≡· (pos (suc m)) t

module Scale (B : Pointed₀) where
  module A = LineAdjunction.On B 1
  L = Ω B
  G = π'Gr 1 L
  Map = S₊∙ 2 →∙ L

  mul : ℕ → Map → Map
  mul zero f = const∙ _ _
  mul (suc n) f = A.join f (mul n f)

  abstract
    value : (n : ℕ) (f : Map) (x : S₊ 2) → fst (mul n f) x ≡ power n (fst f x)
    value zero f x = refl
    value (suc n) f x = cong (fst f x ∙_) (value n f x)

    class : (n : ℕ) (f : Map) → ST.∣ mul n f ∣₂ ≡ pos n ℤ[ G ]· ST.∣ f ∣₂
    class zero f = refl
    class (suc n) f = cong ST.∣_∣₂ (A.combine f (mul n f))
      ∙ cong (·π' 1 ST.∣ f ∣₂) (class n f)

  opposite : Map → Map
  opposite f = (sym ∘ fst f) , cong sym (snd f)
  signed : ℤ → Map → Map
  signed (pos n) f = mul n f
  signed (negsuc n) f = opposite (mul (suc n) f)
  integer : ℤ → typ L → typ L
  integer (pos n) = power n
  integer (negsuc n) = sym ∘ power (suc n)

  abstract
    evaluate : (a : ℤ) (f : Map) (x : S₊ 2) → fst (signed a f) x ≡ integer a (fst f x)
    evaluate (pos n) = value n
    evaluate (negsuc n) f x = cong sym (value (suc n) f x)

    inverse : (f : Map) → ST.∣ opposite f ∣₂ ≡ GroupStr.inv (snd G) ST.∣ f ∣₂
    inverse f = GroupTheory.invUniqueR G {g = ST.∣ f ∣₂} (cong ST.∣_∣₂ (sym (A.combine f (opposite f))
      ∙ →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ x → rCancel (fst f x))))

    scalar : (a : ℤ) (f : Map) → ST.∣ signed a f ∣₂ ≡ a ℤ[ G ]· ST.∣ f ∣₂
    scalar (pos n) = class n
    scalar (negsuc n) f = inverse (mul (suc n) f)
      ∙ cong (GroupStr.inv (snd G)) (class (suc n) f)
      ∙ sym (ℤ·-negsuc G n ST.∣ f ∣₂)

    lift-extension : (a : ℤ) (f : Map) → Extend (fst f) → Extend (fst (signed a f))
    lift-extension a f = T.map λ { (g , h) → integer a ∘ g ,
      (λ x → cong (integer a) (h x) ∙ sym (evaluate a f _)) }

module On (A B : Pointed₀) (j : Ω A →∙ Ω B)
  (c : GroupEquiv (π'Gr 1 (Ω B)) ℤGroup) where
  module U = Scale A
  module V = Scale B
  read : V.Map → ℤ
  read f = fst (fst c) ST.∣ f ∣₂
  private
    h = π'∘∙Hom 1 j
    s = GroupEquiv→GroupHom c

  abstract
    scale : (u : U.Map) (f : V.Map) → Extend (fst f) →
      Extend (fst (j ∘∙ U.mul (abs (read f)) u))
    scale u f r = T.rec T.squash₁
      (λ p → subst Extend (cong fst p) (V.lift-extension z f r))
      (Iso.fun ST.PathIdTrunc₀Iso eq)
      where
      n : ℕ
      n = abs (read f)
      z : ℤ
      z = adjust (read f) (read (j ∘∙ u))
      eq : ST.∣ V.signed z f ∣₂ ≡ ST.∣ j ∘∙ U.mul n u ∣₂
      eq = V.scalar z f ∙ sym (retEq (fst c) _)
        ∙ cong (invEq (fst c)) (homPresℤ· s ST.∣ f ∣₂ z ∙ swap (read f) (read (j ∘∙ u))
          ∙ sym (homPresℤ· s ST.∣ j ∘∙ u ∣₂ (pos n)))
        ∙ retEq (fst c) (pos n ℤ[ V.G ]· ST.∣ j ∘∙ u ∣₂)
        ∙ sym (cong (fst h) (U.class n u) ∙ homPresℤ· h ST.∣ u ∣₂ (pos n))
