{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Continuation.FiniteBinaryCoordinates where

open import Cubical.Foundations.Prelude hiding (Cube; empty)
open import Cubical.Foundations.Equiv
open import Cubical.Functions.Embedding using (injective→hasPropFibers)
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Unit using (tt; tt*; isContrUnit*)
open import Cubical.Data.Sigma
import Cubical.Data.SumFin as N
import Cubical.Data.Empty as Empty
open import Cubical.Data.FinSet
  using (isFinSet; isFinSetBool; isContr→isFinSet; isFinProp→Dec)
open import Cubical.Data.FinSet.Constructors using (isFinSet×; isFinSetFiber)
open import Cubical.Relation.Nullary using (Dec; yes; no; ¬_)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.Unit using (UnitAbGroup)
open import Cubical.Algebra.AbGroup.Properties using (module AbGroupTheory)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)

Cube : ℕ → AbGroup ℓ-zero
Cube zero = UnitAbGroup
Cube (suc n) = dirProdAb Scalars (Cube n)

finite-cube : (n : ℕ) → isFinSet (Cube n .fst)
finite-cube zero = isContr→isFinSet isContrUnit*
finite-cube (suc n) = isFinSet× (Bool , isFinSetBool) (_ , finite-cube n)

module At (H : AbGroup ℓ-zero) (finite : isFinSet (H .fst))
  (twice : (x : H .fst) → AbGroupStr._+_ (H .snd) x x ≡ AbGroupStr.0g (H .snd)) where

  private
    module A = AbGroupStr (H .snd)
    module C (n : ℕ) = AbGroupStr (Cube n .snd)

  record Span : Type₀ where
    field
      rank : ℕ
      evaluate : AbGroupHom (Cube rank) H
      inject : ∀ {x y} → evaluate .fst x ≡ evaluate .fst y → x ≡ y
    Contains = fiber (evaluate .fst)
    unique : (x : H .fst) → isProp (Contains x)
    unique = injective→hasPropFibers A.is-set inject
    member : (x : H .fst) → Dec (Contains x)
    member x = isFinProp→Dec (isFinSetFiber (_ , finite-cube rank) (_ , finite) (evaluate .fst) x) (unique x)

  private
    initial-span : Span
    Span.rank initial-span = 0
    Span.evaluate initial-span .fst _ = A.0g
    Span.evaluate initial-span .snd = makeIsGroupHom λ _ _ → sym (A.+IdL _)
    Span.inject initial-span p = refl

    module Add (S : Span) (t : H .fst) (new : ¬ Span.Contains S t) where
      open Span S renaming (rank to n)
      module M = IsGroupHom (evaluate .snd)
      e = evaluate .fst
      scale : Bool → H .fst
      scale false = A.0g
      scale true = t
      plus : (a b : Bool) → scale (AbGroupStr._+_ (Scalars .snd) a b) ≡ A._+_ (scale a) (scale b)
      plus false false = sym (A.+IdL _)
      plus false true = sym (A.+IdL _)
      plus true false = sym (A.+IdR _)
      plus true true = sym (twice t)
      use : Cube (suc n) .fst → H .fst
      use (false , x) = e x
      use (true , x) = A._+_ t (e x)
      expands : (z : Cube (suc n) .fst) → use z ≡ A._+_ (scale (z .fst)) (e (z .snd))
      expands (false , x) = sym (A.+IdL (e x))
      expands (true , x) = refl
      hom : AbGroupHom (Cube (suc n)) H
      hom .fst = use
      hom .snd = makeIsGroupHom λ x y → expands (C._+_ (suc n) x y) ∙ cong₂ A._+_
        (plus (x .fst) (y .fst)) (M.pres· (x .snd) (y .snd))
        ∙ AbGroupTheory.comm-4 H _ _ _ _
        ∙ cong₂ A._+_ (sym (expands x)) (sym (expands y))
      disjoint : (x y : Cube n .fst) → ¬ (e x ≡ A._+_ t (e y))
      disjoint x y p = new (C._+_ n x y , M.pres· x y ∙ cong (λ z → A._+_ z (e y)) p
        ∙ sym (A.+Assoc t (e y) (e y)) ∙ cong (A._+_ t) (twice (e y)) ∙ A.+IdR t)
      enlarged : Span
      Span.rank enlarged = suc n
      Span.evaluate enlarged = hom
      Span.inject enlarged {false , x} {false , y} p = cong (false ,_) (inject p)
      Span.inject enlarged {false , x} {true , y} p = Empty.rec (disjoint x y p)
      Span.inject enlarged {true , x} {false , y} p = Empty.rec (disjoint y x (sym p))
      Span.inject enlarged {true , x} {true , y} p =
        cong (true ,_) (inject (GroupTheory.·CancelL (AbGroup→Group H) t p))
      contains : Span.Contains enlarged t
      contains = (true , C.0g n) , cong (A._+_ t) M.pres1 ∙ A.+IdR t

    advance : (S : Span) (t : H .fst) → Σ[ T ∈ Span ] Span.Contains T t ×
      ((z : H .fst) → Span.Contains S z → Span.Contains T z)
    advance S t with Span.member S t
    ... | yes inside = S , inside , λ _ witness → witness
    ... | no new = Add.enlarged S t new , Add.contains S t new , λ z → λ { (x , p) → (false , x) , p }

    scan : (n : ℕ) (xs : N.Fin n → H .fst) → Σ[ S ∈ Span ] ((i : N.Fin n) → Span.Contains S (xs i))
    scan zero xs = initial-span , λ ()
    scan (suc n) xs with scan n (λ i → xs (N.inr i))
    ... | S , cover with advance S (xs (N.inl tt))
    ... | T , head , keep = T , λ { (N.inl tt) → head ; (N.inr i) → keep _ (cover i) }

  Basis = Σ[ n ∈ ℕ ] AbGroupEquiv (Cube n) H

  with-order : (n : ℕ) → H .fst ≃ N.Fin n → Basis
  with-order n order with scan n (invEq order)
  ... | S , cover = Span.rank S , (Span.evaluate S .fst , eqv) , Span.evaluate S .snd
    where
    eqv : isEquiv (Span.evaluate S .fst)
    eqv .equiv-proof x .fst = subst (Span.Contains S) (retEq order x) (cover (order .fst x))
    eqv .equiv-proof x .snd = Span.unique S x _

  basis : PT.∥ Basis ∥₁
  basis = PT.map (with-order (finite .fst)) (finite .snd)
