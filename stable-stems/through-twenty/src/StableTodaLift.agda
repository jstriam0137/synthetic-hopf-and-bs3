{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StableTodaLift where

-- Iterate a triple bracket through the actual suspension homomorphisms.
-- An even number of steps preserves the class, an odd number negates it.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import SuspensionComposition using (S; raise)
open import SpectrumDescent using (outer)
open import SuspendedClasses using (normalize)
import StemSeven.EtaPre as Pre
import NineSpectrumShuffle
import TodaIndeterminacy
import HigherStems.Toda as Toda
import TodaPairRaise
import TodaSuspension

double : ℕ → ℕ
double zero = zero
double (suc k) = suc (suc (double k))

module Raise {a b c d : ℕ} (f : S c →∙ S d) (g : S b →∙ S c) (h : S a →∙ S b) where
  module Br (k : ℕ) = Toda.Bracket (raise c d k f) (raise b c k g) (raise a b k h)
  private
    up = outer a d
    module A (k : ℕ) = GroupStr (snd (π'Gr (suc (k + a)) (S (k + d))))

  abstract
    even : (k : ℕ) (x : Br.Classes 0) → Br.Member 0 x →
      Br.Member (double k) (fst (up (double k)) x)
    even zero x t = t
    even (suc k) x t = TodaPairRaise.Twice.send
      (raise c d n f) (raise b c n g) (raise a b n h)
      (raise c d (suc n) f) (raise b c (suc n) g) (raise a b (suc n) h)
      (raise c d (suc (suc n)) f) (raise b c (suc (suc n)) g) (raise a b (suc (suc n)) h)
      (cong ∣_∣₂ (normalize (n + c) _)) (cong ∣_∣₂ (normalize (n + b) _)) (cong ∣_∣₂ (normalize (n + a) _))
      (cong ∣_∣₂ (normalize (suc n + c) _)) (cong ∣_∣₂ (normalize (suc n + b) _))
      (cong ∣_∣₂ (normalize (suc n + a) _)) (fst (up n) x) (even k x t)
      where
      n : ℕ
      n = double k

    odd : (k : ℕ) (x : Br.Classes 0) → Br.Member 0 x →
      Br.Member (suc (double k)) (A.inv (suc (double k)) (fst (up (suc (double k))) x))
    odd k x t = TodaSuspension.Between.member-at (raise c d n f) (raise b c n g) (raise a b n h)
      (raise c d (suc n) f) (raise b c (suc n) g) (raise a b (suc n) h)
      (cong ∣_∣₂ (normalize (n + c) _)) (cong ∣_∣₂ (normalize (n + b) _)) (cong ∣_∣₂ (normalize (n + a) _))
      (fst (up n) x) (even k x t)
      where
      n : ℕ
      n = double k

-- If all members of the preceding bracket vanish, so does the
-- product of the first letter with every member of the next bracket.
module Shift {a b c : ℕ} {B D : Pointed₀} (f : B →∙ D) (g : S c →∙ B)
  (h : S b →∙ S c) (k : S a →∙ S b) where
  private
    module Z = NineSpectrumShuffle.At f g h k
    module P = Pre.With.At k D
    module Tgt = GroupStr (snd (π'Gr (suc a) D))
    module Inv = GroupTheory (π'Gr (suc a) D)
    module Right = TodaIndeterminacy.Spheres g h k
    module Left = TodaIndeterminacy.Spheres f g h
  abstract
    kill : isConnected 3 (typ D) → ∣ f ∘∙ g ∣₂ ≡ 1π' (suc c) →
      ((x : Z.L.Target) → Left.K.Member x → x ≡ 1π' (suc (suc b))) →
      (y : Z.R.Target) → Right.K.Member y → fst (π'∘∙Hom (suc a) f) y ≡ Tgt.1g
    kill con fg trivial y m = T.rec2 (Tgt.is-set _ _) read (Iso.fun ST.PathIdTrunc₀Iso fg)
      (transport (sym (Right.agree y)) m)
      where
      read : Z.L.Left → Σ[ q ∈ Z.R.Left ] Σ[ r ∈ Z.R.Right ] Z.R.value q r ≡ y →
        fst (π'∘∙Hom (suc a) f) y ≡ Tgt.1g
      read p (q , r , e) = cong (fst (π'∘∙Hom (suc a) f)) (sym e) ∙ sym (Inv.invInv _)
        ∙ cong Tgt.inv (sym (Z.With.shuffle p q r con)
          ∙ cong (fst P.by) (trivial (Z.L.value p q) (transport (Left.agree _) T.∣ p , q , refl ∣₁))
          ∙ IsGroupHom.pres1 (snd P.by)) ∙ Inv.inv1g
