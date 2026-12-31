{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FourthPowerDetection where

-- A homomorphism to a group of exponent two descends through the
-- fourth power on C₈ ⊕ C₈ ⊕ C₂ when it vanishes on an involution
-- which survives modulo doubles.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (fzero; fone)
open import Cubical.Data.Sigma using (≡-×; _×_)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.Cyclic120 using (module Chart)
open import ThreeByThree using (send; Period)
open import ChosenCharts using (C; _⊕_)
open import PeriodCharts using (period)
open IsGroupHom

Model = C 8 ⊕ C 8 ⊕ C 2
private
  module A = GroupStr (snd Model)
  module B = GroupStr (snd (C 8))
  module D = GroupStr (snd (C 2))
  module Eight = Chart 7 (C 8) idGroupEquiv

  axis : fst (C 2) → fst Model
  axis b = fzero , fzero , b

  abstract
    split : (x : fst Model) → Period 4 Model x →
      Σ[ y ∈ fst Model ] x ≡ (pos 2 ℤ[ Model ]· y) A.· axis (snd (snd x))
    split (i , j , b) p =
      let u , m = Eight.divide 3 2 refl i (cong fst p)
          v , n = Eight.divide 3 2 refl j (cong (λ x → fst (snd x)) p)
      in (u , v , fzero) , sym (≡-× (B.·IdR _ ∙ m) (≡-× (B.·IdR _ ∙ n) (D.·IdL b)))

module Detected {G : Group₀} (e : GroupEquiv Model G)
    (r : GroupHom G (C 2))
    (w : fst G) (small : Period 4 G w) (live : ¬ isInKer r w) where
    f = GroupEquiv→GroupHom e
    g = GroupEquiv→GroupHom (invGroupEquiv e)
    bit : fst G → fst (C 2)
    bit x = snd (snd (fst g x))
    abstract
      read : {Z : Group₀} (q : GroupHom G Z) (t : (z : fst G) → Period 2 Z (fst q z))
        (x : fst G) → Period 4 G x → fst q x ≡ fst q (fst f (axis (bit x)))
      read {Z} q t x p =
        let y , b = split (fst g x) (send {n = 4} g x p)
            k = compGroupHom f q
        in cong (fst q) (sym (secEq (fst e) x) ∙ cong (fst f) b)
          ∙ pres· (snd k) (pos 2 ℤ[ Model ]· y) (axis (bit x))
          ∙ cong (λ z → GroupStr._·_ (snd Z) z (fst k (axis (bit x))))
            (homPresℤ· k y (pos 2) ∙ t (fst f y)) ∙ GroupStr.·IdL (snd Z) _

      first : bit w ≡ fone
      first = ℤ/2-elim {A = λ b → bit w ≡ b → bit w ≡ fone}
        (λ p → Empty.rec (live (read r (λ u → period 1 1 (fst r u)) w small
          ∙ cong (λ j → fst r (fst f (axis j))) p ∙ pres1 (snd (compGroupHom f r))))) (λ p → p)
        (bit w) refl

      -- The same bit tests any homomorphism killed by two, even
      -- when it need not vanish on the chosen short generator.
      kernel : {Z : Group₀} (q : GroupHom G Z) (t : (z : fst G) → Period 2 Z (fst q z)) →
        (x : fst G) → Period 4 G x → isInKer r x → isInKer q x
      kernel q t x p k = read q t x p ∙
        ℤ/2-elim {A = λ b → bit x ≡ b → isInKer q (fst f (axis b))}
          (λ _ → pres1 (snd (compGroupHom f q)))
          (λ a → Empty.rec (live
            (read r (λ u → period 1 1 (fst r u)) w small
              ∙ cong (λ j → fst r (fst f (axis j))) (first ∙ sym a)
              ∙ sym (read r (λ u → period 1 1 (fst r u)) x p) ∙ k)))
          (bit x) refl

module With {G F : Group₀} (e : GroupEquiv Model G)
    (r : GroupHom G (C 2)) (h : GroupHom G F) (two : (z : fst F) → Period 2 F z)
    (w : fst G) (small : Period 4 G w) (live : ¬ isInKer r w) (null : isInKer h w) where
  private
    open Detected e r w small live
    abstract
      all : (b : fst (C 2)) → isInKer h (fst f (axis b))
      all = ℤ/2-elim {A = λ b → isInKer h (fst f (axis b))}
        (pres1 (snd (compGroupHom f h)))
        (sym (read h (λ v → two (fst h v)) w small ∙ cong (λ j → fst h (fst f (axis j))) first) ∙ null)

  abstract
    vanishes : (x : fst G) → Period 4 G x → isInKer h x
    vanishes x p = read h (λ v → two (fst h v)) x p ∙ all (bit x)
