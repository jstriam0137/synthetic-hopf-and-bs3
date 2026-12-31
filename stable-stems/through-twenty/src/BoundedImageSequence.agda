{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module BoundedImageSequence where

-- For A → B → C → D exact, test the m-torsion of B on either
-- side, or generate any quotient of B of exponent m from A.

open import Cubical.Foundations.Prelude
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.AbGroup.Base

private module GeneratedFiniteImage where
  -- A bounded quotient of a finitely generated abelian group has
  -- a finite cover, independently of decidability of the relations.
  open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
  open import Cubical.Data.Int.Base using (ℤ; pos)
  open import Cubical.Data.Unit using (tt)
  open import Cubical.Data.Sigma using (_×_)
  open import Cubical.Data.SumFin.Properties using (SumFin≃Fin)
  open import Cubical.Data.FinSet.Base using (isFinSet)
  open import Cubical.Data.FinSet.Properties using (isFinSetFin; EquivPresIsFinSet)
  open import Cubical.Data.FinSet.Constructors using (isFinSetΣ)
  open import Cubical.Algebra.AbGroup.Instances.Int using (ℤAbGroup)
  open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isSurjective)
  open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; compGroupHom)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·ℤ)
  open import RelativeMultiple using (Killed)
  open import GeneratedFrames using (Free; Generated)
  open import FiniteSurjections using (Covered; along; finite)
  import StemThree.CyclicPower as Power
  open IsGroupHom

  module At (m : ℕ) (G : Group₀) (h : Killed (2 + m) G) where
    private
      module A = GroupStr (snd G)
      C = ℤGroup/ (2 + m)
      V : ℕ → Type
      V zero = fst C
      V (suc n) = fst C × V n
      F : ℕ → Group₀
      F n = AbGroup→Group (Free n)
      module Line (q : GroupHom (F 0) G) where
        v = fst q (pos 1)
        module D = Power.Generated G v (suc m) (h v)
        abstract
          value : (x : ℤ) → Σ[ a ∈ fst C ] D.map a ≡ fst q x
          value x = x ℤ[ C ]· (1 , tt) , homPresℤ· D.hom (1 , tt) x
            ∙ cong (x ℤ[ G ]·_) (A.·IdR v)
            ∙ sym (cong (fst q) (sym (rUnitℤ·ℤ x)) ∙ homPresℤ· q (pos 1) x)

      abstract
        size : (n : ℕ) → isFinSet (V n)
        size zero = EquivPresIsFinSet (SumFin≃Fin (2 + m)) isFinSetFin
        size (suc n) = isFinSetΣ (_ , size zero) (λ _ → _ , size n)

      reach : (n : ℕ) (f : GroupHom (F n) G) →
        Σ[ w ∈ (V n → fst G) ] ((x : fst (F n)) → Σ[ a ∈ V n ] w a ≡ fst f x)
      reach zero f = Line.D.map f , Line.value f
      reach (suc n) f = (λ z → Line.D.map line (fst z) A.· fst p (snd z)) , λ { (a , b) →
        let i , q = Line.value line a
            j , r = snd p b
        in (i , j) , cong₂ A._·_ q r ∙ sym (pres· (snd f) (a , z) (pos 0 , b))
          ∙ cong (fst f) (λ t → AbGroupStr.+IdR (snd ℤAbGroup) a t , B.·IdL b t) }
        where
        module B = GroupStr (snd (F n))
        z = B.1g
        line : GroupHom (F 0) G
        line = compGroupHom ((λ a → a , z) , makeIsGroupHom
          (λ x y i → AbGroupStr._+_ (snd ℤAbGroup) x y , sym (B.·IdR z) i)) f
        rest : GroupHom (F n) G
        rest = compGroupHom ((λ w → pos 0 , w) , makeIsGroupHom (λ _ _ → refl)) f
        p = reach n rest

    abstract
      cover : {W : AbGroup ℓ-zero} (f : GroupHom (AbGroup→Group W) G) → Generated W →
        isSurjective f → Covered (fst G)
      cover f span s = T.rec T.squash₁ (λ { (n , g , a) →
        let w , b = reach n (compGroupHom g f)
        in along w (λ x → T.rec T.squash₁ (λ { (y , p) → T.map
          (λ { (v , q) → fst (b v) , snd (b v) ∙ cong (fst f) q ∙ p }) (a y) }) (s x))
          (finite (size n)) }) span

open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInIm; isInKer; isSurjective)
open import Cubical.Algebra.AbGroup.Properties using (multₗHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; idGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import RelativeMultiple using (Divisible; Killed)
open import GeneratedFrames using (Generated)
open import PrimaryVanishing using (Free)
open import FiniteSurjections using (Covered)

import FiniteDivision
open IsGroupHom

module At (m : ℕ) {V : AbGroup ℓ-zero} {B C : Group₀}
  (i : GroupHom (AbGroup→Group V) B) (d : GroupHom B C)
  (ker : (x : fst B) → isInKer d x → isInIm i x) (gen : Generated V) where
  private module L = GroupStr (snd B)
  private module D = FiniteDivision.For V (pos m)

  abstract
    free : Divisible m (AbGroup→Group V) → Free m C → Free m B
    free h j x t = T.rec2 (L.is-set _ _) (λ { (v , q) (a , e) →
      sym q ∙ cong (fst i) (sym (e v) ∙ sym (homPresℤ· (multₗHom V a) v (pos m)))
        ∙ homPresℤ· i _ a ∙ cong (a ℤ[ B ]·_) (homPresℤ· i v (pos m)
          ∙ cong (pos m ℤ[ B ]·_) q ∙ t) ∙ rUnitℤ· B a })
      (ker x (j _ (sym (homPresℤ· d x (pos m)) ∙ cong (fst d) t ∙ pres1 (snd d))))
      (D.scalar {W = V} idGroupHom gen h)

module Cover (k : ℕ) {V : AbGroup ℓ-zero} {B C D M : Group₀}
  (i : GroupHom (AbGroup→Group V) B) (d : GroupHom B C) (j : GroupHom C D)
  (ker : (x : fst B) → isInKer d x → isInIm i x)
  (zero : (x : fst C) → isInIm d x → isInKer j x)
  (exact : (x : fst C) → isInKer j x → isInIm d x)
  (gen : Generated V) (q : GroupHom B M) (sur : isSurjective q)
  (h : Killed (2 + k) M) where
  private
    m = 2 + k
    module L = GroupStr (snd B)
    module R = GroupStr (snd C)
    module U = GroupStr (snd M)
    f = compGroupHom i q
    abstract
      adjust : (x v : fst B) → fst d (pos m ℤ[ B ]· v) ≡ fst d x → isInIm f (fst q x)
      adjust x v e = T.map (λ { (w , t) → w , cong (fst q) t ∙ pres· (snd q) _ _
        ∙ cong (fst q x U.·_) (presinv (snd q) _ ∙ cong U.inv (homPresℤ· q v (pos m) ∙ h _))
        ∙ cong (fst q x U.·_) (GroupTheory.inv1g M) ∙ U.·IdR _ }) (ker (x L.· L.inv (pos m ℤ[ B ]· v)) (pres· (snd d) _ _
          ∙ cong (fst d x R.·_) (presinv (snd d) _ ∙ cong R.inv e) ∙ R.·InvR _))

  abstract
    covered : Divisible m C → Free m D → Covered (fst M)
    covered a b = GeneratedFiniteImage.At.cover k M h {W = V} f gen λ y →
      T.rec T.squash₁ (λ { (x , t) → subst (isInIm f) t (T.rec T.squash₁ (λ { (z , p) →
        T.rec T.squash₁ (λ { (v , e) → adjust x v
          (homPresℤ· d v (pos m) ∙ cong (pos m ℤ[ C ]·_) e ∙ p) })
          (exact z (b _ (sym (homPresℤ· j z (pos m)) ∙ cong (fst j) p ∙ zero _ T.∣ x , refl ∣₁))) })
        (a (fst d x))) }) (sur y)
