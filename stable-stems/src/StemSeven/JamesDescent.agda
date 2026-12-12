{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module StemSeven.JamesDescent where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Fin.Base using (Fin; fzero; fone; flast; toℕ-injective)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Connected using (isConnectedFun≤)
open import Cubical.Homotopy.Group.Base
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import HopfKernel.AttachmentKernel using (post-surjective)
open import StemThree.FiniteFamilyBound
open import StemThree.GroupImageBound using (extension-from-lift)
open import StemThree.BoundTransfers using (group-surjection-bound)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemSeven.JamesBound using (module Reduction; module Five; module Six;
  twelve-eleven; eleven-nine)

module Tiny where
  repeated : (i j k : Fin 2) → (i ≡ j) ⊎ ((j ≡ k) ⊎ (i ≡ k))
  repeated (0 , _) (0 , _) _ = inl (toℕ-injective {k = 2} refl)
  repeated (1 , _) (1 , _) _ = inl (toℕ-injective {k = 2} refl)
  repeated (0 , _) (1 , _) (0 , _) = inr (inr (toℕ-injective {k = 2} refl))
  repeated (0 , _) (1 , _) (1 , _) = inr (inl (toℕ-injective {k = 2} refl))
  repeated (1 , _) (0 , _) (0 , _) = inr (inl (toℕ-injective {k = 2} refl))
  repeated (1 , _) (0 , _) (1 , _) = inr (inr (toℕ-injective {k = 2} refl))
  repeated (suc (suc _) , p) _ _ = Empty.rec p
  repeated _ (suc (suc _) , p) _ = Empty.rec p
  repeated _ _ (suc (suc _) , p) = Empty.rec p

  square : (G : Group₀) → Bound 2 (fst G)
    → (x : fst G) → GroupStr._·_ (snd G) x x ≡ GroupStr.1g (snd G)
  square G bound x = PT.rec (S.is-set _ _) decide (bound 3 family)
    where
    module S = GroupStr (snd G)
    family : Fin 3 → fst G
    family (0 , _) = S.1g
    family (1 , _) = x
    family (2 , _) = x S.· x
    family (suc (suc (suc _)) , p) = Empty.rec p

    trivial : x ≡ S.1g → x S.· x ≡ S.1g
    trivial p = cong (x S.·_) p ∙ S.·IdR x ∙ p

    decide : Labels 2 family → x S.· x ≡ S.1g
    decide (l , f) with repeated (l fzero) (l fone) (l flast)
    ... | inl p = trivial (sym (f fzero fone p))
    ... | inr (inl p) = trivial (GroupTheory.·CancelL G x (sym (f fone flast p) ∙ sym (S.·IdR x)))
    ... | inr (inr p) = sym (f fzero flast p)

open Tiny using (square)

-- A two-element relative term bounds images even after an arbitrary
-- homomorphism out of the target. It also forces a desuspension of
-- twice every class. The lifts stay under propositional truncation.
module Step (r n : ℕ) where
  open Reduction r n
  S = π'Gr (suc n) M.X
  T = π'Gr (suc (suc n)) M.Y
  V = π'Gr (suc n) M.stage
  F = π'Gr n M.Q.fib

  module Given (read-conn : suc (suc n) + 1 ≤ 3 · M.d)
    (rim-conn : suc n + 1 ≤ M.t)
    (upper : Bound 2 (π' (suc n) (S₊∙ M.s))) where

    private
      fibre-bound : Bound 2 (fst F)
      fibre-bound = group-surjection-bound (π'∘∙Hom n M.rim)
        (post-surjective n M.rim (isConnectedFun≤ _ _ _ rim-conn M.rim-connected)) upper

    abstract
      image : {a : ℕ} {G : Group₀} (f : GroupHom T G)
        → ImageBound a (fst f ∘ fst suspension)
        → ImageBound (2 · a) (fst f)
      image f lower =
        precompose-surjection (fst f) (fst R.realize) (R.onto read-conn)
          (extension-from-lift (compGroupHom R.realize f) boundary (fst bottom)
            (λ l g → fibre-bound l (fst boundary ∘ g)) (M.Q.Ker-B→fib⊂Im-A→B n)
            (image-via (fst f ∘ fst R.realize ∘ fst bottom) (fst f ∘ fst suspension)
              (λ x → PT.∣ x , cong (fst f) (sym (R.realize-bottom x)) ∣₁) lower))

      twice : (x : fst T) → isInIm suspension (pos 2 ℤ[ T ]· x)
      twice x = PT.rec PT.squash₁ recover (R.onto read-conn x)
        where
        module U = GroupStr (snd T)
        module W = GroupStr (snd V)

        recover : (Σ[ v ∈ fst V ] fst R.realize v ≡ x)
          → isInIm suspension (pos 2 ℤ[ T ]· x)
        recover (v , p) = PT.map (λ { (a , q) → a ,
          sym (R.realize-bottom a) ∙ cong (fst R.realize) q
            ∙ IsGroupHom.pres· (snd R.realize) v v
            ∙ cong₂ U._·_ p p ∙ cong (x U.·_) (sym (U.·IdR x)) })
          (M.Q.Ker-B→fib⊂Im-A→B n (v W.· v)
            (IsGroupHom.pres· (snd boundary) v v ∙ square F fibre-bound (fst boundary v)))

module UpSix = Step 4 11
module UpFive = Step 3 10
module ToSeven = UpSix.Given (4 , refl) (3 , refl) twelve-eleven
module ToSix = UpFive.Given (2 , refl) (1 , refl) eleven-nine

double : GroupHom (π'Gr 11 (S₊∙ 5)) (π'Gr 13 (S₊∙ 7))
double = compGroupHom Five.suspension Six.suspension

abstract
  bound : ImageBound 30 (fst double) → Bound 120 (π' 14 (S₊∙ 7))
  bound lower = Six.from-rim (4 , refl) (3 , refl) twelve-eleven
    (ToSix.image Six.suspension lower)

  descend : (x : π' 14 (S₊∙ 7)) → isInIm double (pos 4 ℤ[ π'Gr 13 (S₊∙ 7) ]· x)
  descend x = PT.rec PT.squash₁ (λ { (y , p) → PT.map
    (λ { (z , q) → z , cong (fst Six.suspension) q
      ∙ homPresℤ· Six.suspension y (pos 2)
      ∙ cong (pos 2 ℤ[ UpSix.T ]·_) p ∙ sym (multiply UpSix.T x 2 2) })
    (ToSix.twice y) }) (ToSeven.twice x)
