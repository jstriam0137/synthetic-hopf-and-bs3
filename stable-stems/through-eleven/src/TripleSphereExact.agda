{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TripleSphereExact where

-- For a degree-three map acting by tripling in adjacent dimensions,
-- exactness gives period nine on the fibre. If both outer terms have
-- period two, the fibre group vanishes.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (Pointed₀)
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Loopspace using (Ω; Ω^_)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'Gr≅πGr; GrIso-πΩ-π; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupIso; isInjective)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupIso; invGroupIso; GroupIso→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemThree.TwoPrimaryReadout using (multiply)
open import TripleSphereFibre using (module F; Period)
open IsGroupHom

S = S₊∙ 11
G : ℕ → _
G n = π'Gr n S

Scale : ℕ → Type₀
Scale n = (x : fst (G n)) → fst (F.A→B n) x ≡ pos 3 ℤ[ G n ]· x

abstract
  fixed : (n : ℕ) → Scale n → Period 2 n S → (x : fst (G n)) → fst (F.A→B n) x ≡ x
  fixed n s two x = s x ∙ cong (GroupStr._·_ (snd (G n)) x) (two x) ∙ GroupStr.·IdR (snd (G n)) x

  injective : (n : ℕ) → Scale n → Period 2 n S → isInjective (F.A→B n)
  injective n s two x e = sym (fixed n s two x) ∙ e

  trivial : (n : ℕ) → isInjective (F.A→B n) → Scale (suc n) → Period 2 (suc n) S →
    Period 1 n F.fib
  trivial n mono next two x = GroupStr.·IdR (snd (π'Gr n F.fib)) x
    ∙ T.rec (ST.squash₂ _ _) (λ { (v , e) → sym e ∙
      F.Im-A→B⊂Ker-B→fib n v T.∣ v , fixed (suc n) next two v ∣₁ })
      (F.Ker-fib→A⊂Im-B→fib n x
        (mono _ (F.Im-fib→A⊂Ker-A→B n _ T.∣ x , refl ∣₁)))

  nine : (n : ℕ) → Scale n → Scale (suc n) → Period 9 n F.fib
  nine n a b x = multiply (π'Gr n F.fib) x 3 3
    ∙ T.rec (ST.squash₂ _ _) (λ { (y , p) → cong (pos 3 ℤ[ π'Gr n F.fib ]·_) (sym p)
      ∙ sym (homPresℤ· (F.B→fib n) y (pos 3))
      ∙ F.Im-A→B⊂Ker-B→fib n _ T.∣ y , b y ∣₁ })
      (F.Ker-fib→A⊂Im-B→fib n (pos 3 ℤ[ π'Gr n F.fib ]· x)
        (homPresℤ· (F.fib→A n) x (pos 3) ∙ sym (a (fst (F.fib→A n) x))
          ∙ F.Im-fib→A⊂Ker-A→B n _ T.∣ x , refl ∣₁))

shift : (n : ℕ) (Z : Pointed₀) → GroupIso (π'Gr n (Ω Z)) (π'Gr (suc n) Z)
shift n Z = compGroupIso (π'Gr≅πGr n (Ω Z)) (compGroupIso
  (GrIso-πΩ-π {A = Z} n) (invGroupIso (π'Gr≅πGr (suc n) Z)))

layers : (r n : ℕ) → GroupIso (π'Gr n ((Ω^ r) F.fib)) (π'Gr (r + n) F.fib)
layers zero n = idGroupIso
  where open import Cubical.Algebra.Group.MorphismProperties using (idGroupIso)
layers (suc r) n = compGroupIso (shift n ((Ω^ r) F.fib))
  (subst (GroupIso (π'Gr (suc n) ((Ω^ r) F.fib))) (cong (λ m → π'Gr m F.fib) (+-suc r n))
    (layers r (suc n)))
  where open import Cubical.Data.Nat using (+-suc)

abstract
  up : (d r n : ℕ) → Period d (r + n) F.fib → Period d n ((Ω^ r) F.fib)
  up d r n period x = isoFunInjective (fst (layers r n)) _ _
    (homPresℤ· (GroupIso→GroupHom (layers r n)) x (pos d)
      ∙ period _ ∙ sym (pres1 (snd (layers r n))))
