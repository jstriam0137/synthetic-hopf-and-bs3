{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module BinaryPassage where

-- An order-two class detected by H gives a coordinate in the
-- image of f, even when f is not injective. For the other summand
-- we only need coordinates on f(ker H).

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Morphisms using
  (GroupHom; GroupEquiv; IsGroupHom; isInIm; isInKer; isInjective; isSurjective; bijIso)
open import Cubical.Algebra.Group.MorphismProperties using
  (compGroupHom; BijectionIsoToGroupEquiv; idGroupHom; compGroupEquiv; GroupEquivDirProd; idGroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.TorsionTransfer using (Comm)
open import SevenSplit using (C₂; module Extend)
open IsGroupHom

open import StableStems.TwoValues using (module Pair)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import StemSeven.JamesCyclicImage using (module Argument)

module Step {A G Y B : Group₀} (comm : Comm G)
    (H : GroupHom G Y) (c : fst G) (two : pos 2 ℤ[ G ]· c ≡ GroupStr.1g (snd G))
    (live : ¬ isInKer H c)
    (spans : (x : fst G) → Σ[ k ∈ ℕ ] pos k ℤ[ Y ]· fst H c ≡ fst H x)
    (f : GroupHom G B) (invisible : (x : fst G) → isInKer f x → isInKer H x)
    (a : GroupHom A G) (zero : (x : fst A) → isInKer H (fst a x))
    (mono : isInjective (compGroupHom a f))
    (lifts : (x : fst G) → isInKer H x → isInIm (compGroupHom a f) (fst f x)) where
  private
    module X = GroupStr (snd G)
    module V = GroupStr (snd Y)
    module W = GroupStr (snd B)
    module Z = Extend A G a comm c two
    module U = Pair Y (fst H c)
      (sym (homPresℤ· H c (pos 2)) ∙ cong (fst H) two ∙ pres1 (snd H))

  hom : GroupHom (DirProd A C₂) B
  hom = compGroupHom Z.hom f

  abstract
    first : (x : fst A) → fst hom (x , (0 , tt)) ≡ fst f (fst a x)
    first x = cong (fst f) (Z.first x)

    last : fst hom (GroupStr.1g (snd A) , (1 , tt)) ≡ fst f c
    last = cong (fst f) Z.last

    injective : isInjective hom
    injective (x , b) = ℤ/2-elim {A = λ j → isInKer hom (x , j) →
      (x , j) ≡ (GroupStr.1g (snd A) , (0 , tt))}
      (λ p → ≡-× (mono x (sym (first x) ∙ p)) refl)
      (λ p → Empty.rec (live (sym (V.·IdL _) ∙ cong (V._· fst H c) (sym (zero x))
        ∙ sym (pres· (snd H) (fst a x) c) ∙ invisible _ p))) b

    covers : (x : fst G) → isInIm hom (fst f x)
    covers x with subst U.Either (snd (spans x)) (U.times (fst (spans x)))
    ... | inl z = T.map (λ { (v , t) → (v , (0 , tt)) , first v ∙ t }) (lifts x z)
    ... | inr z = T.map (λ { (v , t) → (v , (1 , tt)) ,
      pres· (snd f) (fst a v) c ∙ cong (W._· fst f c) t
        ∙ sym (pres· (snd f) (x X.· X.inv c) c)
        ∙ cong (fst f) (sym (X.·Assoc x (X.inv c) c)
          ∙ cong (x X.·_) (X.·InvL c) ∙ X.·IdR _) })
      (lifts (x X.· X.inv c) (pres· (snd H) _ _
        ∙ cong₂ V._·_ z (presinv (snd H) c) ∙ V.·InvR _))

  chart : isSurjective f → GroupEquiv (DirProd A C₂) B
  chart onto = BijectionIsoToGroupEquiv (bijIso hom injective
    (λ b → T.rec T.squash₁ (λ { (x , e) → T.map
      (λ { (y , p) → y , p ∙ e }) (covers x) }) (onto b)))

-- Stable coordinates suffice if stabilization is injective on the
-- indicated image. No splitting of the other directions is needed.
module Through {A G B S : Group₀} (h : GroupHom G B) (up : GroupHom B S)
    (cancel : (x : fst G) → isInKer up (fst h x) → isInKer h x)
    (a : GroupHom A G) (e : GroupEquiv A S)
    (mark : (v : fst A) → fst up (fst h (fst a v)) ≡ fst (fst e) v) where
  private module T₀ = Argument (compGroupHom h up) h cancel
  abstract
    injective : isInjective (compGroupHom a h)
    injective v p = sym (retEq (fst e) v) ∙ cong (invEq (fst e))
      (sym (mark v) ∙ cong (fst up) p ∙ pres1 (snd up) ∙ sym (pres1 (snd e)))
      ∙ retEq (fst e) _

    covers : (x : fst G) → isInIm (compGroupHom a h) (fst h x)
    covers x = let t = fst up (fst h x)
                   v = invEq (fst e) t
      in T.∣ v , T₀.transfer (fst a v) x (mark v ∙ secEq (fst e) t) ∣₁
