{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TodaFibreDegree where

-- The fibre interpretation of a terminal degree in a Toda bracket.
-- If b f g is null, a choice of nullhomotopy lifts f g to fib b.
-- The connecting map on the bracket computes the multiple of that lift.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.GroupoidLaws using (rUnit; lUnit; cong-∙; cong-∙∙)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn)
open import Cubical.HITs.Susp using (merid; toSusp)
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupIso→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import HigherStems.ScalarComposition using (degree; source-degree)
open import SuspendedClasses using (pointed)
import HigherStems.Toda as Toda
import AdditiveAdjunction

module On (n : ℕ) {X : Pointed₀} {D : Type₀} (b : typ X → D)
    (cn : isConnected 3 D) (cf : isConnectedFun 3 b) where
  Y : Pointed₀
  Y = D , b (pt X)
  i : X →∙ Y
  i = b , refl
  module L = π'LES i
  F = L.fib
  H = π'Gr (suc n) Y
  K = π'Gr n F
  proj = L.fib→A n
  enter = L.A→B (suc n)
  module A = AdditiveAdjunction.On.At Y n
  r : Ω Y →∙ F
  r = (λ p → pt X , sym p) , refl
  δ : GroupHom H K
  δ = compGroupHom (GroupIso→GroupHom A.adj) (π'∘∙Hom n r)

  private
    abstract
      move : (x : typ X) (v : b x ≡ pt Y) (s : x ≡ pt X) →
        Path (typ F) (x , v) (pt X , sym (sym v ∙ cong b s ∙ refl))
      move x v s = J (λ z t → (w : b z ≡ pt Y) →
        Path (typ F) (z , w) (pt X , sym (sym w ∙ cong b (sym t) ∙ refl)))
        (λ w → cong (pt X ,_) (cong sym
          (rUnit (sym w) ∙ cong (sym w ∙_) (rUnit refl)))) (sym s) v

      boundary : (g : S₊∙ (suc (suc n)) →∙ X) → isInKer δ (fst enter ∣ g ∣₂)
      boundary g = pointed (cf (pt Y)) (r ∘∙ A.down (i ∘∙ g)) (const∙ _ _)
        (funExt λ x → cong (λ z → pt X , sym z) (compare x)
          ∙ (λ j → loop x (~ j) , λ k → b (loop x (~ j ∧ ~ k))))
        where
        module B = AdditiveAdjunction.On.At X n
        loop : (x : S₊ (suc n)) → pt X ≡ pt X
        loop = fst (B.down g)
        compare : (x : S₊ (suc n)) → fst (A.down (i ∘∙ g)) x ≡ cong b (loop x)
        compare x = cong (λ z → sym z ∙∙ cong (b ∘ fst g) (toSusp (S₊∙ (suc n)) x) ∙∙ z)
          (sym (rUnit (cong b (snd g))))
          ∙ sym (cong-∙∙ b (sym (snd g)) (cong (fst g) (toSusp (S₊∙ (suc n)) x)) (snd g))

  abstract
    zero : (x : fst (π'Gr (suc n) X)) → isInKer δ (fst enter x)
    zero = ST.elim (λ _ → ST.isSetPathImplicit) boundary

    projects : (x : fst H) → isInKer proj (fst δ x)
    projects = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
      cong ∣_∣₂ (constantPointed≡ _ refl)

  module Terminal {C : Pointed₀} (f : C →∙ X) (g : S₊∙ (suc n) →∙ C) (k : ℕ) where
    h = degree n k
    module U = Toda.Bracket (i ∘∙ f) g h

    Witness : fst H → Type₀
    Witness x = T.∥ Σ[ v ∈ fst K ] (fst proj v ≡ ∣ f ∘∙ g ∣₂) ×
      (pos k ℤ[ K ]· v ≡ fst δ x) ∥₁

    private
      module With (p : U.LeftNull) (q : U.RightNull) where
        z : S₊ (suc n) → typ F
        z x = fst f (fst g x) , λ j → fst (p j) x
        m = U.representative p q
        a : S₊ (suc n) → typ (Ω Y)
        a = U.loop p q

        abstract
          square : (x : S₊ (suc n)) → z (fst h x) ≡ fst r (a x)
          square x = move _ (snd (z (fst h x))) (s ∙ snd f)
            ∙ cong (λ w → pt X , sym (sym (snd (z (fst h x))) ∙ w))
              (sym (rUnit _) ∙ cong-∙ b s (snd f) ∙ cong (cong b s ∙_) (rUnit (cong b (snd f))))
            where
            s : fst f (fst g (fst h x)) ≡ fst f (pt C)
            s j = fst f (fst (q j) x)

          normalized : (a (ptSn (suc n)) ≡ refl) → (x : S₊ (suc n)) →
            fst (A.down m) x ≡ a x
          normalized e x = sym (rUnit _)
            ∙ cong-∙ (fst m) (merid x) (sym (merid (ptSn (suc n))))
            ∙ cong (a x ∙_) (cong sym e) ∙ sym (rUnit _)

          build : (e : z (ptSn (suc n)) ≡ pt F) → (l : a (ptSn (suc n)) ≡ refl) →
            Witness (U.value (p , q))
          build e l = T.∣ ∣ z , e ∣₂ ,
            pointed (isConnectedFun→isConnected 3 (isConnectedComp (λ _ → tt) b 3
              (isConnected→isConnectedFun 3 cn) cf)) ((fst , refl) ∘∙ (z , e)) (f ∘∙ g) refl ,
            sym (source-degree n k (z , e))
              ∙ pointed (cf (pt Y)) ((z , e) ∘∙ h) (r ∘∙ A.down m)
                (funExt λ x → square x ∙ cong (fst r) (sym (normalized l x))) ∣₁

          witness : Witness (U.value (p , q))
          witness = Tr.rec T.squash₁ (λ e → Tr.rec T.squash₁ (build e)
              (fst (isConnectedPath 1 (isConnectedPath 2 cn (pt Y) (pt Y)) (a (ptSn (suc n))) refl)))
            (fst (isConnectedPath 1 (isConnectedSubtr 2 1 (cf (pt Y))) (z (ptSn (suc n))) (pt F)))

    abstract
      lift-value : (x : fst H) → U.Member x → Witness x
      lift-value x = T.rec T.squash₁ λ { ((p , q) , e) → subst Witness e (With.witness p q) }
