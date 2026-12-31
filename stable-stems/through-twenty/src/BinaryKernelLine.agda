{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module BinaryKernelLine where

-- An exact sequence 0 → L → K → B → 0 with K a Klein group and
-- B of order two determines L and its generator without any choices.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq; equivEq)
open import Cubical.Data.Sum.Base as Sum using (_⊎_)
open import Cubical.Data.Fin.Base using (Fin; fzero; fone)
open import Cubical.Data.Nat.Properties using (snotz)
open import Cubical.Data.Sigma using (≡-×; _×_)
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_; ℤ/2-elim)
open import Cubical.Algebra.Group.Subgroup using (kerGroup; kerGroup≡)
open import StemThree.FiniteFamilyBound using (Bound; pair-label; pair-label-injective)
import BoundaryLine
import TwoClassGroup
open IsGroupHom

B = ℤGroup/ 2
K = DirProd B B

private
  module X = GroupStr (snd K)
  left right : fst K
  left = fone , fzero
  right = fzero , fone

  bound : Bound 4 (fst K)
  bound n f = T.∣ (λ i → pair-label (f i)) , (λ i j → pair-label-injective {2} {2}
    {f i} {f j}) ∣₁

  zero-or-one : (i : Fin 2) → (i ≡ fzero) ⊎ (i ≡ fone)
  zero-or-one = ℤ/2-elim {A = λ i → (i ≡ fzero) ⊎ (i ≡ fone)} (Sum.inl refl) (Sum.inr refl)

unique : (A : Group₀) → isProp (GroupEquiv B A)
unique A e d = GroupEquiv≡ (equivEq (funExt
  (ℤ/2-elim {A = λ i → fst (fst e) i ≡ fst (fst d) i}
    (pres1 (snd e) ∙ sym (pres1 (snd d))) one)))
  where
  y = fst (fst e) fone
  one : y ≡ fst (fst d) fone
  one = Sum.rec (λ p → Empty.rec (snotz (cong fst (sym (retEq (fst e) fone) ∙
      cong (invEq (fst e)) (sym (secEq (fst d) y) ∙ cong (fst (fst d)) p ∙ pres1 (snd d)
        ∙ sym (pres1 (snd e))) ∙ retEq (fst e) fzero))))
    (λ p → sym (secEq (fst d) y) ∙ cong (fst (fst d)) p) (zero-or-one (invEq (fst d) y))

module Onto {W : Group₀} (d : GroupHom K W) (w : GroupEquiv B W)
  (onto : isSurjective d) where
  private
    module Y = GroupStr (snd W)
    a = fst (fst w) fone
    distinct : {i j : Fin 2} → fst (fst w) i ≡ fst (fst w) j → i ≡ j
    distinct {i} {j} p = sym (retEq (fst w) i) ∙ cong (invEq (fst w)) p ∙ retEq (fst w) j

    bit : (x : fst W) → (x ≡ Y.1g) ⊎ (x ≡ a)
    bit x = Sum.rec (λ p → Sum.inl (sym (secEq (fst w) x) ∙ cong (fst (fst w)) p ∙ pres1 (snd w)))
      (λ p → Sum.inr (sym (secEq (fst w) x) ∙ cong (fst (fst w)) p))
      (zero-or-one (invEq (fst w) x))

    point : Σ[ x ∈ fst K ] (isInKer d x × (¬ (x ≡ X.1g)))
    point with bit (fst d left) | bit (fst d right)
    ... | Sum.inl p | _ = left , p , (λ z → snotz (cong (λ i → fst (fst i)) z))
    ... | _ | Sum.inl p = right , p , (λ z → snotz (cong (λ i → fst (snd i)) z))
    ... | Sum.inr p | Sum.inr q = (left X.· right) ,
      (pres· (snd d) left right ∙ cong₂ Y._·_ p q ∙ sym (pres· (snd w) fone fone) ∙ pres1 (snd w)) ,
      (λ z → snotz (cong (λ i → fst (fst i)) z))

    x = fst point
    twice : (v : fst K) → v X.· v ≡ X.1g
    twice (i , j) = ≡-× (both i) (both j)
      where
      action = GroupStr._·_ (snd B)
      both : (k : Fin 2) → action k k ≡ fzero
      both = ℤ/2-elim {A = λ k → action k k ≡ fzero} refl refl

    module Kernel = BoundaryLine.At {n = 2} d bound (fst (fst w)) distinct
      (λ i → onto (fst (fst w) i)) x (fst (snd point)) (twice x) (snd (snd point))
    z : fst (kerGroup d)
    z = x , fst (snd point)
    module V = GroupStr (snd (kerGroup d))
    cover : (u : fst (kerGroup d)) → T.∥ (u ≡ V.1g) ⊎ (u ≡ z) ∥₁
    cover u = T.map (Sum.rec (λ p → Sum.inl (kerGroup≡ d p)) (λ p → Sum.inr (kerGroup≡ d p)))
      (Kernel.cases (fst u) (snd u))

    module One = TwoClassGroup.At (kerGroup d) z (λ p → snd (snd point) (cong fst p)) cover

  chart : GroupEquiv B (kerGroup d)
  chart = One.equivalence

module Exact {G A W : Group₀} (h : GroupHom G A) (d : GroupHom A W)
  (inj : isInjective h) (zero : (x : fst G) → isInKer d (fst h x))
  (lift : (y : fst A) → isInKer d y → isInIm h y)
  (onto : isSurjective d) (k : GroupEquiv K A) (w : GroupEquiv B W) where
  private
    e = GroupEquiv→GroupHom k
    f = compGroupHom e d
    all : isSurjective f
    all z = T.map (λ { (v , t) → invEq (fst k) v , cong (fst d) (secEq (fst k) v) ∙ t }) (onto z)
    module D = Onto f w all
    g = compGroupHom h (GroupEquiv→GroupHom (invGroupEquiv k))
    into : GroupHom G (kerGroup f)
    fst into x = fst g x , cong (fst d) (secEq (fst k) (fst h x)) ∙ zero x
    snd into = makeIsGroupHom λ x y → kerGroup≡ f (pres· (snd g) x y)
    mono : isInjective into
    mono x p = inj x (sym (secEq (fst k) (fst h x)) ∙ cong (fst e) (cong fst p) ∙ pres1 (snd e))
    surj : isSurjective into
    surj (z , p) = T.map (λ { (u , r) → u , kerGroup≡ f (cong (invEq (fst k)) r ∙ retEq (fst k) z) })
      (lift (fst e z) p)

  chart : GroupEquiv B G
  chart = compGroupEquiv D.chart (invGroupEquiv (BijectionIsoToGroupEquiv (bijIso into mono surj)))
