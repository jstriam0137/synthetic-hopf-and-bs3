{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StableConeRange where

-- The comparison starts at degree 47, but the fibre is known to be
-- connected only through the lower end of the stable range. Fill in
-- the intervening degrees from the last geometric presentation.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_; +-comm)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomHom∙; 0ₕ∙)
open import HopfInvariantOne.Geometry.FiniteEMConnectivity using (connected-type-≤)
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
open import SingleEMBasis using (below)
open import AdamsExtension using (Stage)
open import StableTower using (module Step₁₂)
open import StableProfiles
import StableTerminal as Terminal
import MooreClass as Class
open IsGroupHom

interval : (P : ℕ → Type) (N : ℕ) → ((i : ℕ) → i ≤ 12 → P i) →
  ((r : ℕ) → r ≤ N → P (13 + r)) → (i : ℕ) → i ≤ 13 + N → P i
interval P N lo hi i h = dispatch (splitℕ-≤ 13 i)
  where
  dispatch : (13 ≤ i) ⊎ (i < 13) → P i
  dispatch (inr p) = lo i (pred-≤-pred p)
  dispatch (inl (r , p)) = let e = +-comm 13 r ∙ p in
    subst P e (hi r (≤-+-cancelˡ {k = 13} (subst (_≤ 13 + N) (sym e) h)))

module At (s : Stage 32 34 P10 P11 R11) (v : Step₁₂.Choice s) where
  module M = Terminal.At s v using (X; x; f; K; connected; onto)
  open M using (X; x)
  private module H = Class.At 44 X x using (S; C; module D; Target)
  open H using (S; C)
  private
    source : (i : ℕ) → i ≤ 13 → (z : coHomRed (32 + i) ℤ/2 X) → z ≡ 0ₕ∙ _
    source zero h z = isContr→isProp (below X 32 (connected-type-≤ 34 35 ≤-sucℕ M.connected)) z _
    source 1 h z = isContr→isProp (below X 33 M.connected) z _
    source (suc (suc i)) h z = T.rec (ST.squash₂ _ _) (λ w → sym (snd w)
      ∙ cong (fst g) (isContr→isProp trivial (fst w) _) ∙ pres1 (snd g))
      (M.onto i (≤-trans hi (21 , refl)) z)
      where
      hi : i ≤ 11
      hi = pred-≤-pred (pred-≤-pred h)
      g = coHomHom∙ {G = ℤ/2} (34 + i) M.f
      trivial = below M.K (34 + i) (connected-type-≤ (36 + i) 47
        (≤-+ˡ {k = 36} hi) (isConnectedEM 46))

    module E (i : ℕ) = LES.Sequence H.D.double ℤ/2 (33 + i)
    module U (i : ℕ) = LES.Suspension ℤ/2 (32 + i)

  abstract
    suspended : (i : ℕ) → i ≤ 13 → (z : coHomRed (33 + i) ℤ/2 S) → z ≡ 0ₕ∙ _
    suspended i h z = sym (U.up-down i {A = X} z)
      ∙ cong (fst (U.up i {A = X})) (source i h (fst (U.down i {A = X}) z))
      ∙ pres1 (snd (U.up i {A = X}))

    cone : (i : ℕ) → i ≤ 12 → (z : coHomRed (34 + i) ℤ/2 C) → z ≡ 0ₕ∙ _
    cone i h z = T.rec (ST.squash₂ _ _) (λ w → sym (snd w)
      ∙ cong (fst (E.connecting i)) (suspended i (≤-trans h ≤-sucℕ) (fst w))
      ∙ pres1 (snd (E.connecting i)))
      (E.kernel-quotient-image-connecting i z
        (suspended (suc i) (suc-≤-suc h) (fst (E.E⁺.quotient-pullback i) z)))

    target : (i : ℕ) → i ≤ 12 → (z : coHomRed (34 + i) ℤ/2 H.Target) → z ≡ 0ₕ∙ _
    target i h z = isContr→isProp (below H.Target (34 + i) (connected-type-≤ (36 + i) 48
        (≤-+ˡ {k = 36} h) (isConnectedEM 47))) z _
