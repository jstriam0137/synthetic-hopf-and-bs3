{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineJamesFour where

-- The two possibilities for a group of order four with marked
-- involution b. A lift a of the other coset supplies the second
-- generator in the split case and the generator in the cyclic case.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (secEq; retEq; invEq; isEquiv; rCancelIsEquiv)
open import Cubical.Foundations.Isomorphism using (Iso; invIso; isoToIsEquiv)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Nat using (suc; snotz)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Fin.Properties using (Iso-Fin×Fin-Fin·)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sum using (_⊎_; inl; inr; isProp⊎)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_; ≡-×)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; GroupEquiv; isInjective; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using
  (makeIsGroupHom; isInjective→isMono; GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_; ℤ/2-elim)
open import Cubical.Algebra.AbGroup.Base using (Group→AbGroup)
open import Cubical.Algebra.AbGroup.Properties using (module AbGroupTheory)
open import StemSeven.TorsionTransfer using (Comm)
open import StemThree.FiniteFamilyBound using (Bound)
open import StemThree.BoundExhaustion using (finite-equivalence)
open import StemThree.CyclicPower using (module Generated)

C₂ = ℤGroup/ 2
K = DirProd C₂ C₂
C₄ = ℤGroup/ 4

module Mark (G : Group₀) (b : fst G) where
  private module M = GroupStr (snd G)
  open IsGroupHom

  Split = Σ[ e ∈ GroupEquiv K G ] fst (fst e) ((1 , tt) , (0 , tt)) ≡ b
  Cyclic = Σ[ e ∈ GroupEquiv C₄ G ] fst (fst e) (2 , tt) ≡ b

  -- This alternative is a proposition even though the nonzero
  -- coset has two possible lifts.
  Cases = T.∥ Split ∥₁ ⊎ T.∥ Cyclic ∥₁

  private
    twice-zero : (x : fst K) → pos 2 ℤ[ K ]· x ≡ GroupStr.1g (snd K)
    twice-zero (x , y) = ≡-× (both x) (both y)
      where
      both : (i : Fin 2) → pos 2 ℤ[ C₂ ]· i ≡ (0 , tt)
      both = ℤ/2-elim {A = λ i → pos 2 ℤ[ C₂ ]· i ≡ (0 , tt)} refl refl

  abstract
    exponent : Split → (x : fst G) → pos 2 ℤ[ G ]· x ≡ M.1g
    exponent (e , _) x = cong (pos 2 ℤ[ G ]·_) (sym (secEq (fst e) x))
      ∙ sym (homPresℤ· (GroupEquiv→GroupHom e) (invEq (fst e) x) (pos 2))
      ∙ cong (fst (fst e)) (twice-zero _) ∙ pres1 (snd e)

    mutually-exclusive : Split → Cyclic → Empty.⊥
    mutually-exclusive s (e , _) = snotz (cong fst
      (sym (retEq (fst e) (2 , tt)) ∙ cong (invEq (fst e))
        (homPresℤ· (GroupEquiv→GroupHom e) (1 , tt) (pos 2)
          ∙ exponent s _ ∙ sym (pres1 (snd e))) ∙ retEq (fst e) (0 , tt)))

    unique : isProp Cases
    unique = isProp⊎ T.squash₁ T.squash₁ (T.rec2 Empty.isProp⊥ mutually-exclusive)

  module With (comm : Comm G) (small : Bound 4 (fst G))
    (nz : ¬ (b ≡ M.1g)) (bb : pos 2 ℤ[ G ]· b ≡ M.1g)
    (a : fst G) (na : ¬ (a ≡ M.1g)) (distinct : ¬ (a ≡ b)) where

    module Binary (aa : pos 2 ℤ[ G ]· a ≡ M.1g) where
      private
        u = Generated.hom G b 1 bb
        v = Generated.hom G a 1 aa

        pair : GroupHom K G
        fst pair (i , j) = fst u i M.· fst v j
        snd pair = makeIsGroupHom λ { (i , j) (k , l) →
          cong₂ M._·_ (pres· (snd u) i k) (pres· (snd v) j l)
            ∙ AbGroupTheory.comm-4 (Group→AbGroup G comm) _ _ _ _ }

        first : fst pair ((1 , tt) , (0 , tt)) ≡ b
        first = M.·IdR _ ∙ M.·IdR _

        second : fst pair ((0 , tt) , (1 , tt)) ≡ a
        second = M.·IdL _ ∙ M.·IdR _

        abstract
          injective : isInjective pair
          injective ((0 , _) , (0 , _)) _ = refl
          injective ((0 , _) , (1 , _)) e = Empty.rec (na (sym second ∙ e))
          injective ((1 , _) , (0 , _)) e = Empty.rec (nz (sym first ∙ e))
          injective ((1 , _) , (1 , _)) e = Empty.rec (distinct (GroupTheory.·CancelL G b
            (sym (cong₂ M._·_ (M.·IdR b) (M.·IdR a)) ∙ e ∙ sym bb ∙ cong (b M.·_) (M.·IdR b))))
          injective ((suc (suc _) , ()) , _)
          injective (_ , (suc (suc _) , ()))

          complete : isEquiv (fst pair)
          complete = rCancelIsEquiv (fst pair) (Iso.inv code)
            (finite-equivalence M.is-set small (fst pair ∘ Iso.inv code) λ {i} {j} r →
              sym (Iso.sec code i) ∙ cong (Iso.fun code) (isInjective→isMono pair injective r)
                ∙ Iso.sec code j) (isoToIsEquiv (invIso code))
            where
            code : Iso (Fin 2 × Fin 2) (Fin 4)
            code = Iso-Fin×Fin-Fin·

      equivalence : Split
      equivalence = ((fst pair , complete) , snd pair) , first

      on-lift : fst (fst (fst equivalence)) ((0 , tt) , (1 , tt)) ≡ a
      on-lift = second

    module Double (ab : pos 2 ℤ[ G ]· a ≡ b) where
      private
        four : pos 4 ℤ[ G ]· a ≡ M.1g
        four = M.·Assoc a a _ ∙ cong₂ M._·_ (cong (a M.·_) (sym (M.·IdR a)) ∙ ab) ab
          ∙ cong (b M.·_) (sym (M.·IdR b)) ∙ bb
        powers = Generated.hom G a 3 four

        abstract
          injective : isInjective powers
          injective (0 , _) _ = refl
          injective (1 , _) e = Empty.rec (na (sym (M.·IdR a) ∙ e))
          injective (2 , _) e = Empty.rec (nz (sym ab ∙ e))
          injective (3 , _) e = Empty.rec (na (sym (M.·IdR a) ∙ cong (a M.·_) (sym e) ∙ four))
          injective (suc (suc (suc (suc _))) , ())

      equivalence : Cyclic
      equivalence = ((fst powers , finite-equivalence M.is-set small (fst powers)
        (isInjective→isMono powers injective)) , snd powers) , ab

      on-lift : fst (fst (fst equivalence)) (1 , tt) ≡ a
      on-lift = M.·IdR _

    classify : (pos 2 ℤ[ G ]· a ≡ M.1g) ⊎ (pos 2 ℤ[ G ]· a ≡ b) → Cases
    classify (inl u) = inl T.∣ Binary.equivalence u ∣₁
    classify (inr v) = inr T.∣ Double.equivalence v ∣₁
