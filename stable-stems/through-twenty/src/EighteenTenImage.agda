{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EighteenTenImage where

-- The two axes on S⁹ survive two suspensions. The first
-- has order two on S¹¹ and is independent of the second.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Fin.Base using (Fin; fone; fzero)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties

private module MidpointQuotient where
  -- The image of C₄ × C₂ when the midpoint of the first factor
  -- dies, the second factor survives and the kernel has exponent two.
  open import Cubical.Foundations.Equiv using (invEq; secEq)
  open import Cubical.Foundations.Isomorphism using (invIso)
  open import Cubical.Data.Nat using (suc)
  open import Cubical.Data.Fin.Properties using (Iso-Fin×Fin-Fin·)
  open import Cubical.Data.Unit using (tt)
  open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
  open import StemSeven.TorsionTransfer using (Comm)
  open import StemThree.FiniteFamilyBound
  open import StemThree.BoundTransfers using (isomorphism-bound; fin-bound)
  open import Cubical.Algebra.Group.DirProd using () renaming (DirProd to _⊕_)
  open import Cubical.Algebra.Group.Instances.IntMod using () renaming (ℤGroup/_ to C)
  open import Cubical.Data.Sigma using (≡-×)
  open import CyclicDyadicPair using (Independent)
  import DyadicImage
  open IsGroupHom

  X = C 4 ⊕ C 2
  Y = C 2 ⊕ C 2
  a b m : fst X
  a = fone , fzero
  b = fzero , fone
  m = (2 , tt) , fzero

  module At {G H : Group₀} (c : Comm H) (f : GroupHom G H) (e : GroupEquiv X G)
    (d : isInKer f (fst (fst e) m)) (v : ¬ isInKer f (fst (fst e) b))
    (k : (x : fst X) → isInKer f (fst (fst e) x) → GroupStr._·_ (snd X) x x ≡ GroupStr.1g (snd X)) where
    module D = DyadicImage.At c f
    private
      module A = GroupStr (snd H)
      h = compGroupHom (GroupEquiv→GroupHom e) f
      r : fst Y → fst H
      r ((0 , _) , j) = fst h (fzero , j)
      r ((1 , _) , j) = fst h (fone , j)
      r ((2 , ()) , _)

      abstract
        move : (x : fst X) → fst h (GroupStr._·_ (snd X) x m) ≡ fst h x
        move x = pres· (snd h) x m ∙ cong (fst h x A.·_) d ∙ A.·IdR _

        reps : (x : fst X) → Σ[ u ∈ fst Y ] r u ≡ fst h x
        reps ((0 , _) , j) = (fzero , j) , refl
        reps ((1 , _) , j) = (fone , j) , refl
        reps ((2 , _) , j) = (fzero , j) , sym (move (fzero , j))
          ∙ cong (fst h) (≡-× refl (GroupStr.·IdR (snd (C 2)) j))
        reps ((3 , _) , j) = (fone , j) , sym (move (fone , j))
          ∙ cong (fst h) (≡-× refl (GroupStr.·IdR (snd (C 2)) j))
        reps ((4 , ()) , _)

        bound : ImageBound 4 (fst f)
        bound = image-via (fst f) r (λ x → let i , q = reps (invEq (fst e) x) in
          T.∣ i , q ∙ cong (fst f) (secEq (fst e) x) ∣₁)
          (source-bound r (isomorphism-bound (invIso (Iso-Fin×Fin-Fin· {2} {2})) (fin-bound 4)))

        nonzero : ¬ (m ≡ GroupStr.1g (snd X))
        nonzero p = Cubical.Data.Nat.snotz (cong (λ x → fst (fst x)) p)

        right : fst h b A.· fst h b ≡ A.1g
        right = sym (pres· (snd h) b b) ∙ pres1 (snd h)

        axes : Independent H 0 0 (fst h a) (fst h b)
        axes = (sym (pres· (snd h) a a) ∙ d) , right , (λ p → nonzero (k a p)) ,
          v , λ p → nonzero (k (GroupStr._·_ (snd X) a b)
            (pres· (snd h) a b ∙ cong (A._· fst h b) p ∙ right))

      u : fst X → fst D.image
      u x = fst h x , T.∣ fst (fst e) x , refl ∣₁
      module W = D.Axes 0 0 0 0 refl refl (u a) (u b) axes bound

    abstract
      chart : GroupEquiv Y D.image
      chart = W.chart

      first : fst (fst (fst chart) (fone , fzero)) ≡ fst h a
      first = cong fst W.first

      second : fst (fst (fst chart) (fzero , fone)) ≡ fst h b
      second = cong fst W.second

open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Nat using (ℕ; _^_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'-comm; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import DyadicScale using (doubles)
import Cubical.Data.Empty as Empty
open import ThreeByThree using (send; Period)
open import EighteenNineBound using (B; E₉)
open import EighteenNineImage as Image using (a; b; separate; live; chart; module D)
open import EighteenTenAttachment using (boundary; suspends)
open import EighteenTenFibre using (E₁₀; module On; P)
open import TenLetterComparison using (extension)
import EighteenTenLine as Line
import EighteenSevenEta as S
module Q = MidpointQuotient
open IsGroupHom

after = compGroupHom D.include E₁₀
private
  module A = GroupStr (snd B)
  h = compGroupHom (GroupEquiv→GroupHom chart) D.include

  abstract
    lift-kernel : (r : ℕ) (x : fst B) → Period (2 ^ r) B x → isInKer E₁₀ x → isInIm P x
    lift-kernel r x t z = T.rec T.squash₁ (λ { (j , p) → On.lift j p Line.two r x t z }) extension

    killed : isInKer after (fst (fst chart) Q.m)
    killed = cong (fst E₁₀) (pres· (snd h) Q.a Q.a ∙ doubles B 1 (fst h Q.a)
      ∙ cong (pos 2 ℤ[ B ]·_) Image.first) ∙ suspends

    seen : ¬ isInKer after (fst (fst chart) Q.b)
    seen p = T.rec Empty.isProp⊥ (λ { (x , q) → T.rec Empty.isProp⊥
      (λ { (i , t) → no i (t ∙ q) }) (Line.cover x) })
      (lift-kernel 1 b (send {n = 2} E₉ _ (send {n = 2} S.double S.y S.two))
        (cong (fst E₁₀) (sym Image.second) ∙ p))
      where
      no : (i : Fin 2) → ¬ (Line.code i ≡ b)
      no = ℤ/2-elim {A = λ i → ¬ (Line.code i ≡ b)}
        (λ t → live (sym t)) (λ t → separate (sym boundary ∙ t))

    eight : (x : fst D.image) → Period 8 B (fst x)
    eight x = T.rec (ST.squash₂ _ _)
      (λ { (v , t) → subst (Period 8 B) t (send {n = 8} E₉ (fst v) (snd v)) }) (snd x)

    kernel : (x : fst Q.X) → isInKer after (fst (fst chart) x) →
      GroupStr._·_ (snd Q.X) x x ≡ GroupStr.1g (snd Q.X)
    kernel x p = sym (retEq (fst chart) _)
      ∙ cong (invEq (fst chart)) (Σ≡Prop (λ _ → T.squash₁)
        (pres· (snd h) x x ∙ doubles B 1 (fst h x) ∙ small ∙ sym (pres1 (snd h))))
      ∙ retEq (fst chart) _
      where
      small : Period 2 B (fst h x)
      small = T.rec (ST.squash₂ _ _) (λ { (v , q) → subst (Period 2 B) q
        (send {n = 2} P v (Line.two v)) }) (lift-kernel 3 _ (eight (fst (fst chart) x)) p)

module Result = Q.At (π'-comm 27 {A = S₊∙ 11}) after chart killed seen kernel

plane : GroupEquiv Q.Y Result.D.image
plane = Result.chart

abstract
  first : fst (fst (fst plane) (fone , fzero)) ≡ fst E₁₀ a
  first = Result.first ∙ cong (fst E₁₀) Image.first

  second : fst (fst (fst plane) (fzero , fone)) ≡ fst E₁₀ b
  second = Result.second ∙ cong (fst E₁₀) Image.second
