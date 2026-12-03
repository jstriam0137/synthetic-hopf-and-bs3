{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.ColoredCobarBundledGroups where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.List.Base using (List)
open import Cubical.Data.Unit using (Unit; tt; isSetUnit)
open import Cubical.Data.Sigma using (ΣPathP)
import Cubical.Data.Vec.Base as Vec
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.Pi using (ΠAbGroup)
open import Cubical.Algebra.AbGroup.Instances.DirectProduct using (AbDirProd)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import HopfInvariantOne.Algebra.ColoredOrderedBlockComplex using (Cell; no-colors; skip; end; more)
import HopfInvariantOne.Algebra.ColoredCobarFiniteComparison as Comp

module At (A : Type₀) (combine : A → A → List A) (G : AbGroup ℓ-zero)
  (twice : ∀ x → AbGroupStr._+_ (G .snd) x x ≡ AbGroupStr.0g (G .snd)) (m : ℕ) where
  module F = Comp.At A combine G twice m
  open AbGroupStr (G .snd) using (0g; _+_; +Assoc; +IdR; +IdL; +Comm; is-set)
  private
    scalar = makeAbGroup 0g _+_ (λ x → x) is-set +Assoc +IdR twice +Comm
    trivial = makeAbGroup tt (λ _ _ → tt) (λ x → x) isSetUnit (λ _ _ _ → refl) (λ _ → refl) (λ _ → refl) (λ _ _ → refl)
    Chead : ℕ → AbGroup ℓ-zero
    Chead j = ΠAbGroup {X = Vec.Vec A j} (λ _ → ΠAbGroup {X = Cell m (suc j)} (λ _ → scalar))
    Nhead : ℕ → AbGroup ℓ-zero
    Nhead j = ΠAbGroup {X = Vec.Vec A j} (λ _ → scalar)
  addN : ∀ j n → F.Normal j n → F.Normal j n → F.Normal j n
  addN j zero tt tt = tt
  addN j (suc n) (v , vs) (w , ws) = (λ t → v t + w t) , addN (suc j) n vs ws

  Colored Normal : ℕ → ℕ → AbGroup ℓ-zero
  Colored j n .fst = F.Colored j n
  Colored j n .snd .AbGroupStr.0g = F.cz j n
  Colored j n .snd .AbGroupStr._+_ = F.addC j n
  Colored j n .snd .AbGroupStr.-_ x = x
  Colored j zero .snd .AbGroupStr.isAbGroup = AbGroupStr.isAbGroup (trivial .snd)
  Colored j (suc n) .snd .AbGroupStr.isAbGroup = AbGroupStr.isAbGroup (AbDirProd (Chead j) (Colored (suc j) n) .snd)
  Normal j n .fst = F.Normal j n
  Normal j n .snd .AbGroupStr.0g = F.nz j n
  Normal j n .snd .AbGroupStr._+_ = addN j n
  Normal j n .snd .AbGroupStr.-_ x = x
  Normal j zero .snd .AbGroupStr.isAbGroup = AbGroupStr.isAbGroup (trivial .snd)
  Normal j (suc n) .snd .AbGroupStr.isAbGroup = AbGroupStr.isAbGroup (AbDirProd (Nhead j) (Normal (suc j) n) .snd)

  private
    constant-add : ∀ {n k} v w (x : Cell n k) → F.C.constant (v + w) x ≡ F.C.constant v x + F.C.constant w x
    constant-add v w no-colors = refl
    constant-add v w (skip x) = constant-add v w x
    constant-add v w (end x) = constant-add v w x
    constant-add v w (more x) = sym (+IdL 0g)
    include-add : ∀ j n a b → F.include j n (addN j n a b) ≡ F.addC j n (F.include j n a) (F.include j n b)
    include-add j zero tt tt = refl
    include-add j (suc n) (v , vs) (w , ws) = ΣPathP (funExt (λ t → funExt (constant-add (v t) (w t))) , include-add (suc j) n vs ws)
  inclusion : ∀ j n → AbGroupHom (Normal j n) (Colored j n)
  inclusion j n .fst = F.include j n
  inclusion j n .snd = makeIsGroupHom (include-add j n)
