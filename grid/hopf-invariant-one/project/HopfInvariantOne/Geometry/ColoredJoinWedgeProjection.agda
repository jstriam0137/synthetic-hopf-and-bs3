{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Geometry.ColoredJoinWedgeProjection where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Data.Sum.Properties using (discrete⊎)
open import Cubical.Relation.Nullary using (Discrete; yes; no)
open import Cubical.HITs.Pushout.Base using (cofib∙; inl; inr; push)
open import HopfInvariantOne.Geometry.ColoredJoinSkeleton
open import HopfInvariantOne.Geometry.ColoredJoinCells
open import HopfInvariantOne.Geometry.ColoredJoinFacetIncidence using (Label; read)
open import HopfInvariantOne.Geometry.ColoredJoinAttachingMaps
import HopfInvariantOne.Geometry.ColoredJoinAttachmentBase as Base
import HopfInvariantOne.Geometry.ColoredJoinAttachmentInduction as Universal
import HopfInvariantOne.Geometry.ColoredJoinTotalAttachment as Total
import HopfInvariantOne.Geometry.ColoredJoinLayerSummands as Summands
import HopfInvariantOne.Geometry.IndexedWedgeMapping as Wedge
import HopfInvariantOne.Geometry.ColoredJoinProjectionNull as Null
import HopfInvariantOne.Geometry.ColoredJoinProjectionSelected as Diagonal
import HopfInvariantOne.Geometry.CofiberCounit as C

face-equality : (ps : Colors) (s : ℕ) → Discrete (Face ps s)
face-equality [] s ()
face-equality (P ∷ ps) zero = discrete⊎ (face-equality ps zero) (λ _ _ → yes refl)
face-equality (P ∷ ps) (suc s) = discrete⊎ (face-equality ps (suc s)) (face-equality ps s)

module At (ps : Colors) (s : ℕ) (u : Face ps s) where
  private
    module A = Base.Actual ps s
    module E = Total.Excision A.wall A.face
    bd = into (pair s)
    module S = Summands.Split (Label ps s) (λ _ → bd)
    module W = Wedge.Family (Label ps s) (λ _ → cofib∙ bd)
    Z = chart ps s u
    module M = W.Maps Z
    a = E.equivalence A.named (Universal.universal ps s)
    q = on-layer (projection ps s u)
    from-raw = q ∘∙ ≃∙map a
    selected = Diagonal.At.selected ps s u
  in-wedge : W.W →∙ Z
  in-wedge = from-raw ∘∙ ≃∙map (invEquiv∙ S.split)

  private
    local : (l : Label ps s) → ≃∙map a ∘∙ S.local l ≡ C.cofiber-map∙ bd (step (skeleton ps) s)
      (attach (attachment ps s l)) (read ps s l) (square (attachment ps s l))
    local l = ΣPathP (funExt (λ { (inl tt) → refl ; (inr d) → refl ; (push b j) → refl }) , sym (rUnit refl))

    original : (l : Label ps s) → in-wedge ∘∙ W.enter l ≡ Null.At.restriction ps s u l
    original l = cong (in-wedge ∘∙_) (sym (S.on-cell l))
      ∙ ∘∙-assoc from-raw (≃∙map (invEquiv∙ S.split)) (≃∙map S.split ∘∙ S.local l)
      ∙ cong (from-raw ∘∙_) (sym (∘∙-assoc (≃∙map (invEquiv∙ S.split)) (≃∙map S.split) (S.local l))
        ∙ cong (_∘∙ S.local l) (≃∙→ret/sec∙ S.split .fst) ∙ ∘∙-idʳ (S.local l))
      ∙ ∘∙-assoc q (≃∙map a) (S.local l) ∙ cong (q ∘∙_) (local l)

    Motive : (w : Face ps s) → u ≡ w → Type₀
    Motive w _ = parameter ps s w → cofib∙ bd →∙ Z
    matched : (v : Face ps s) → u ≡ v → parameter ps s v → cofib∙ bd →∙ Z
    matched v = J Motive selected
    matching : (v : Face ps s) (p : u ≡ v) (z : parameter ps s v) →
      Null.At.restriction ps s u (v , z) ≡ matched v p z
    matching v = J (λ v p → (z : parameter ps s v) → Null.At.restriction ps s u (v , z) ≡ matched v p z)
      (λ z → Diagonal.At.component ps s u z ∙ sym (cong (λ (h : parameter ps s u → cofib∙ bd →∙ Z) → h z) (JRefl Motive selected)))

  entry : (l : Label ps s) → cofib∙ bd →∙ Z
  entry (v , z) with face-equality ps s u v
  ... | yes p = matched v p z
  ... | no neq = const∙ _ _

  private
    local-value : (l : Label ps s) → Null.At.restriction ps s u l ≡ entry l
    local-value (v , z) with face-equality ps s u v
    ... | yes p = matching v p z
    ... | no neq = Null.off-diagonal ps s u v z neq

  selected-summand : in-wedge ≡ M.rec entry
  selected-summand = M.ext λ l → original l ∙ local-value l ∙ sym (funExt⁻ (M.read-rec entry) l)
