{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module OctonionicSignedColumn where

-- Wherever S¹⁴ → ΩS¹⁵ is onto on π, the octonionic splitting reads
-- the first Whitehead coordinate as ±2. This gives bounds on both
-- sides of the attaching homomorphism in the same range.

open import Cubical.Foundations.Prelude
import Cubical.HITs.PropositionalTruncation as T

private module SignedColumn where
  -- A splitting and an attaching map whose first component is
  -- multiplication by n, with either sign. Two consequences are
  -- useful together. The kernel of the attaching map, even modulo
  -- the bottom, is killed by n. After killing the column, n times
  -- every class is in the image of the bottom.
  open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
  open import Cubical.Data.Nat using (ℕ)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.Data.Sigma using (≡-×)
  open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
  open import Cubical.Algebra.Group.DirProd using (DirProd)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; GroupEquiv; isInIm; isInKer)
  open import Cubical.Algebra.Group.MorphismProperties using
    (compGroupHom; makeIsGroupHom; invGroupEquiv; GroupEquiv→GroupHom)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
  open import ThreeByThree using (Period)
  import StemSeven.Signs as Signs
  open IsGroupHom

  module At {U D G : Group₀} (e : GroupEquiv (DirProd U D) G)
    (bottom : GroupHom D G) (column : GroupHom U G) (n : ℕ) where
    private
      module A = GroupStr (snd U)
      module B = GroupStr (snd D)
      module C = GroupStr (snd G)
      module S = Signs.At U
      f = GroupEquiv→GroupHom e
      project : GroupHom (DirProd U D) U
      project = fst , makeIsGroupHom (λ _ _ → refl)
      second : GroupHom (DirProd U D) D
      second = snd , makeIsGroupHom (λ _ _ → refl)
      read = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv e)) project

    Section = (y : fst D) → fst f (A.1g , y) ≡ fst bottom y
    Marked : fst U → Type₀
    Marked x = T.∥ Σ[ y ∈ fst D ]
      Signs.At.Signed G (fst f (pos n ℤ[ U ]· x , y)) (fst column x) ∥₁

    Mark = (x : fst U) → Marked x

    module Given (base : Section) (mark : Mark) where
      abstract
        kernel : (x : fst U) → isInIm bottom (fst column x) → Period n U x
        kernel x t = T.rec (A.is-set _ _) (λ { (v , q) →
          sym (cong fst (retEq (fst e) (pos n ℤ[ U ]· x , v))) ∙ S.zero (S.map read q)
            (T.rec (A.is-set _ _) (λ { (y , p) → cong (fst read) (sym (base y ∙ p))
              ∙ cong fst (retEq (fst e) (A.1g , y)) }) t) }) (mark x)

      module After {Y : Group₀} (E : GroupHom G Y)
        (zero : (x : fst U) → isInKer E (fst column x)) where
        private
          module R = Signs.At Y
          module V = GroupStr (snd Y)
          p = compGroupHom f E
          abstract
            adjust : (x : fst U) (v y : fst D) → isInKer p (x , v) →
              fst E (fst bottom (B.inv v B.· y)) ≡ fst p (x , y)
            adjust x v y t = cong (fst E) (sym (base _))
              ∙ sym (V.·IdL _) ∙ cong (V._· fst p (A.1g , B.inv v B.· y)) (sym t)
              ∙ sym (pres· (snd p) (x , v) (A.1g , B.inv v B.· y))
              ∙ cong (fst p) (≡-× (A.·IdR x)
                (B.·Assoc v (B.inv v) y ∙ cong (B._· y) (B.·InvR v) ∙ B.·IdL _))

        abstract
          image : (z : fst G) → isInIm (compGroupHom bottom E) (pos n ℤ[ Y ]· fst E z)
          image z = let x , y = invEq (fst e) z in T.map (λ { (v , q) →
            B.inv v B.· (pos n ℤ[ D ]· y) , adjust (pos n ℤ[ U ]· x) v (pos n ℤ[ D ]· y) (R.zero (R.map E q) (zero x))
            ∙ cong (fst p) (sym (≡-× (homPresℤ· project (x , y) (pos n))
              (homPresℤ· second (x , y) (pos n))))
            ∙ homPresℤ· p (x , y) (pos n) ∙ cong (pos n ℤ[ Y ]·_) (cong (fst E) (secEq (fst e) z)) })
            (mark x)

open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInjective; isSurjective)
open import BS3OctonionicProjection using (projection)
open import OctonionicSplitting using (splitting; formula)
import NineKernel
import OctonionicSquare

open IsGroupHom

module At (m : ℕ) where
  module P = NineKernel.James.Degree 6 m
  E₇ = suspMapπ'Hom {A = S₊∙ 7} m
  E₁₄ = suspMapπ'Hom {A = S₊∙ 14} m
  private module C = SignedColumn.At (splitting m) E₇ P.attaching 2
  private
    module A = GroupStr (snd (π'Gr (suc m) (S₊∙ 8)))
    module V = GroupStr (snd (π'Gr m (S₊∙ 7)))
    post = π'∘∙Hom (suc m) projection
    e = fst (splitting m)
    abstract
      base : C.Section
      base y = formula m (1π' (suc (suc m))) y ∙ cong (A._· fst E₇ y) (pres1 (snd post)) ∙ A.·IdL _

      marked : isSurjective E₁₄ → C.Mark
      marked onto x = T.rec T.squash₁ (λ { (z , p) → subst C.Marked p (below z) }) (onto x)
        where
        below : (z : π' (suc m) (S₊∙ 14)) → C.Marked (fst E₁₄ z)
        below = S.elim (λ _ → isProp→isSet T.squash₁) λ g →
          T.∣ V.inv (OctonionicSquare.On.bottom m g) , OctonionicSquare.On.coordinates m g ∣₁

  abstract
    mono : isInjective E₇
    mono y p = cong snd (sym (retEq e (1π' (suc (suc m)) , y))
      ∙ cong (invEq e) (base y ∙ p ∙ sym (pres1 (snd (splitting m)))) ∙ retEq e (1π' (suc (suc m)) , V.1g))

  module Via (onto : isSurjective E₁₄) where
    module R = C.Given base (marked onto)
    open R public using (kernel)
    open R.After P.E P.killed public using (image)
