{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ConeEdge where

-- The two adjacent exactness assertions for the bottom inclusion
-- of a cofiber. Blakers–Massey supplies the required lifting range.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Isomorphism using (Iso; isoToIsEquiv)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Sigma using (_×_; ΣPathP)
open import Cubical.Data.Unit using (tt; Unit)
import Cubical.HITs.Pushout as P
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.BlakersMassey using (module BlakersMassey□)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer; isSurjective; isInjective)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import Cubical.Data.Int.Base using (pos)
open import HopfKernel.AttachmentKernel using (post-injective; post-surjective)
open IsGroupHom

module At {A B : Pointed₀} (a b : ℕ) (f : A →∙ B)
  (c : isConnected (suc a) (typ A)) (d : isConnectedFun (suc b) (fst f)) where
  Y = P.cofib∙ (fst f)
  j : B →∙ Y
  j = P.inr , sym (cong P.inr (snd f)) ∙ sym (P.push (pt A))
  module L = π'LES j

  private
    module BM = BlakersMassey□ (λ _ → tt) (fst f) a b (isConnected→isConnectedFun _ c) d
    reverse : Iso (Σ (Unit × typ B) BM.PushoutPath×) (typ L.fib)
    Iso.fun reverse ((tt , z) , p) = z , sym p
    Iso.inv reverse (z , p) = (tt , z) , sym p
    Iso.sec reverse _ = refl
    Iso.ret reverse _ = refl

    gap : A →∙ L.fib
    fst gap = Iso.fun reverse ∘ BM.toPullback
    snd gap = ΣPathP (snd f , compPath-filler' (sym (cong P.inr (snd f))) (sym (P.push (pt A))))

  module In (n : ℕ) (r : suc n + 1 ≤ a + b) where
    H = π'Gr n A
    K = π'Gr (suc n) Y
    u = π'∘∙Hom n f
    v = π'∘∙Hom n gap
    δ = L.B→fib n
    private
      onto : isSurjective v
      onto = post-surjective n gap (isConnectedFun≤ _ _ _ r (isConnectedComp _ _ _
        (isEquiv→isConnected _ (isoToIsEquiv reverse) _) BM.isConnected-toPullback))

      agrees : (x : fst H) → fst (L.fib→A n) (fst v x) ≡ fst u x
      agrees = ST.elim (λ _ → ST.isSetPathImplicit) λ g → cong ST.∣_∣₂
        (sym (∘∙-assoc (fst , refl) gap g) ∙ cong (_∘∙ g) (ΣPathP (refl , sym (rUnit (snd f)))))

      kernel : (x : fst K) (z : fst H) → fst v z ≡ fst δ x → isInKer u z
      kernel x z p = sym (agrees z) ∙ cong (fst (L.fib→A n)) p
        ∙ L.Im-B→fib⊂Ker-fib→A n _ T.∣ x , refl ∣₁

    abstract
      exact : (x : fst (π'Gr n B)) → isInKer (L.A→B n) x → isInIm u x
      exact x p = T.rec T.squash₁ (λ { (z , t) → T.map
        (λ { (w , e) → w , sym (agrees w) ∙ cong (fst (L.fib→A n)) e ∙ t })
        (onto z) }) (L.Ker-A→B⊂Im-fib→A n x p)

      lifts : isInjective u → isSurjective (L.A→B (suc n))
      lifts inj x = L.Ker-B→fib⊂Im-A→B n x (T.rec (ST.squash₂ _ _) (λ { (z , p) → sym p
        ∙ cong (fst v) (inj z (kernel x z p)) ∙ pres1 (snd v) }) (onto (fst δ x)))

      multiples : (k : ℕ) → ((z : fst H) → isInKer u z → pos k ℤ[ H ]· z ≡ 1π' (suc n)) →
        (x : fst K) → isInIm (L.A→B (suc n)) (pos k ℤ[ K ]· x)
      multiples k kill x = L.Ker-B→fib⊂Im-A→B n _ (homPresℤ· δ x (pos k)
        ∙ T.rec (ST.squash₂ _ _) (λ { (z , p) → cong (pos k ℤ[ π'Gr n L.fib ]·_) (sym p)
           ∙ sym (homPresℤ· v z (pos k)) ∙ cong (fst v) (kill z (kernel x z p)) ∙ pres1 (snd v) })
           (onto (fst δ x)))

      -- One more degree of connectivity turns an exponent bound
      -- in the cofiber into a bound for the kernel of f.
      reflect : suc n + 2 ≤ a + b → (k : ℕ) →
        ((x : fst K) → pos k ℤ[ K ]· x ≡ 1π' (suc (suc n))) →
        (z : fst H) → isInKer u z → pos k ℤ[ H ]· z ≡ 1π' (suc n)
      reflect range k kill z q = post-injective n gap
        (isConnectedFun≤ _ _ _ range (isConnectedComp _ _ _
          (isEquiv→isConnected _ (isoToIsEquiv reverse) _) BM.isConnected-toPullback)) _
        (homPresℤ· v z (pos k) ∙ T.rec (ST.squash₂ _ _) (λ { (x , t) →
          cong (pos k ℤ[ π'Gr n L.fib ]·_) (sym t) ∙ sym (homPresℤ· δ x (pos k))
            ∙ cong (fst δ) (kill x) ∙ pres1 (snd δ) })
            (L.Ker-fib→A⊂Im-B→fib n _ (agrees z ∙ q)))
