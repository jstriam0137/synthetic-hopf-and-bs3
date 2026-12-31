{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CofiberBracketShuffle where

-- For a lift of Σg into Cf the composite with Σh factors on the
-- bottom cell. The bottom value comes from precisely the same two
-- nullhomotopies, without taking a coset of possible differences.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.Pushout as P
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected using (isConnected; isConnectedPath; isConnectedPathP)
open import Cubical.Homotopy.Group.Base using (-π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
import NineSpectrumShuffle
open ST using (∣_∣₂)

module At {ℓ m n : ℕ} {D : Pointed₀} (f : S₊∙ (suc ℓ) →∙ D)
  (g : S₊∙ (suc m) →∙ S₊∙ (suc ℓ)) (h : S₊∙ (suc n) →∙ S₊∙ (suc m)) where
  module A = PointedArrow f
  module T = NineSpectrumShuffle.At A.quotient f g h
  open T.L public using (coextension; lift)
  private
    u = A.quotient ∘∙ f
    v = const∙ (S₊∙ (suc ℓ)) A.Cofiber
    hom : fst u ≡ fst v
    hom = funExt λ x → sym (P.push x)
    Q = PathP (λ i → hom i (pt (S₊∙ (suc ℓ))) ≡ pt A.Cofiber) (snd u) (snd v)

    abstract
      recover : (p : Q) (q : T.L.Right) → T.L.value (ΣPathP (hom , p)) q ≡ ∣ coextension q ∣₂
      recover p q = cong ∣_∣₂ (cong (_∘∙ coextension q) identity ∙ ∘∙-idʳ _)
        where
        identity : T.L.extension (ΣPathP (hom , p)) ≡ idfun∙ A.Cofiber
        identity = ΣPathP (funExt (λ { (P.inl tt) → refl ; (P.inr x) → refl ; (P.push x i) → refl }) , refl)

  abstract
    shuffle : isConnected 3 (typ A.Cofiber) → (q : T.L.Right) (r : T.R.Right) →
      ∣ coextension q ∘∙ suspMap n h ∣₂ ≡ -π' (suc n) (ST.map (A.quotient ∘∙_) (T.R.value q r))
    shuffle c q r = Tr.rec (ST.squash₂ _ _) (λ p →
      cong (ST.map (_∘∙ suspMap n h)) (sym (recover p q))
      ∙ T.With.shuffle (ΣPathP (hom , p)) q r c)
      (fst (isConnectedPathP 1 {A = λ i → hom i (pt (S₊∙ (suc ℓ))) ≡ pt A.Cofiber}
        (isConnectedPath 2 c _ _) (snd u) (snd v)))
