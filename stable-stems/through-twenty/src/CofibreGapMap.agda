{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module CofibreGapMap where

-- The pointed Blakers–Massey comparison for a cofibre.
-- Its projection is the original map in all homotopy groups.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Isomorphism using (Iso; isoToIsEquiv; invIso)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Foundations.HLevels using (isPropΠ; isOfHLevel)
open import Cubical.Foundations.Path using (compPathl-cancel)
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-suc)
open import Cubical.Data.Sigma using (_×_; ΣPathP; fiberProjIso)
open import Cubical.Data.Unit using (Unit; tt)
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.BlakersMassey using (module BlakersMassey□)
open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'∘∙Hom)
open import Cubical.Homotopy.Group.LES using (module π'LES)

module At (a b : ℕ)
    {A Z : Pointed₀} (cA : isConnected (suc a) (typ A))
    (h : A →∙ Z) (ch : isConnectedFun (suc b) (fst h)) where
  Y : Pointed₀
  Y = P.cofib (fst h) , P.inl tt
  j : Z →∙ Y
  j = P.inr , sym (cong P.inr (snd h)) ∙ sym (P.push (pt A))

  module L = π'LES j
  private
    module BM = BlakersMassey□ (λ _ → tt) (fst h) a b
      (isConnected→isConnectedFun _ cA) ch

    reverse : Iso (Σ (Unit × typ Z) BM.PushoutPath×) (typ L.fib)
    Iso.fun reverse ((tt , z) , p) = z , sym p
    Iso.inv reverse (z , p) = (tt , z) , sym p
    Iso.sec reverse _ = refl
    Iso.ret reverse _ = refl

  gap : A →∙ L.fib
  fst gap = Iso.fun reverse ∘ BM.toPullback
  snd gap = ΣPathP (snd h , compPath-filler' (sym (cong P.inr (snd h))) (sym (P.push (pt A))))

  abstract
    connected : isConnectedFun (a + b) (fst gap)
    connected = isConnectedComp _ _ _ (isEquiv→isConnected _ (isoToIsEquiv reverse) _)
      BM.isConnected-toPullback

    improves : isConnected (suc (a + b)) (typ Y) → isConnectedFun (a + b) (fst h)
    improves c = isConnectedComp fst (fst gap) (a + b) project connected
      where
      project : isConnectedFun (a + b) (λ (z : typ L.fib) → fst z)
      project x = isConnectedRetractFromIso (a + b)
        (invIso (fiberProjIso _ (λ x → fst j x ≡ pt Y) x))
        (isConnectedPath (a + b) c _ _)

    agrees : (n : ℕ) (x : π' (suc n) A) →
      fst (L.fib→A n) (fst (π'∘∙Hom n gap) x) ≡ fst (π'∘∙Hom n h) x
    agrees n = ST.elim (λ _ → ST.isSetPathImplicit) λ g → cong ST.∣_∣₂
      (sym (∘∙-assoc (fst , refl) gap g) ∙ cong (_∘∙ g) (ΣPathP (refl , sym (rUnit (snd h)))))
