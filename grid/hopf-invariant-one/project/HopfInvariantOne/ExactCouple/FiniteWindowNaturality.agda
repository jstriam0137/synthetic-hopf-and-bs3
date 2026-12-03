{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.ExactCouple.FiniteWindowNaturality where

-- Naturality for the heterogeneous finite secondary-differential window.
-- Every map is an actual homomorphism, and the diagram squares are explicit.
-- No geometric tower, E2/Ext comparison, or independence of tower choices is
-- assumed to have been constructed by this generic algebraic theorem.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties
  using (compGroupHom; idGroupHom; GroupHom≡)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetQuotients as SQ
import HopfInvariantOne.Comparison.Homology as H
open import HopfInvariantOne.ExactCouple.FiniteWindow

private
  variable
    ℓ : Level

record SecondaryWindowMap (first second : SecondaryWindow ℓ) : Type ℓ where
  private
    module F = SecondaryWindow first
    module G = SecondaryWindow second
    module FS = H.ShortComplex F.source
    module FT = H.ShortComplex F.target
  field
    source-map : H.ChainMap F.source G.source
    target-map : H.ChainMap F.target G.target
    onB : AbGroupHom F.B G.B
    onC : AbGroupHom F.C G.C
  private
    module S = H.ChainMap source-map
    module T = H.ChainMap target-map
  field
    boundary-square : (e : FS.Middle .fst)
      → onB .fst (F.boundary .fst e)
        ≡ G.boundary .fst (S.onMiddle .fst e)
    step-square : (c : F.C .fst)
      → onB .fst (F.step .fst c) ≡ G.step .fst (onC .fst c)
    layer-square : (c : F.C .fst)
      → T.onMiddle .fst (F.layer .fst c)
        ≡ G.layer .fst (onC .fst c)
    priorBoundary-square : (e : FT.Incoming .fst)
      → onC .fst (F.priorBoundary .fst e)
        ≡ G.priorBoundary .fst (T.onIncoming .fst e)
    nextLayer-square : (b : F.B .fst)
      → S.onOutgoing .fst (F.nextLayer .fst b)
        ≡ G.nextLayer .fst (onB .fst b)

identity-chain-map : (complex : H.ShortComplex ℓ) → H.ChainMap complex complex
identity-chain-map complex = record
  { onIncoming = idGroupHom
  ; onMiddle = idGroupHom
  ; onOutgoing = idGroupHom
  ; incoming-square = λ _ → refl
  ; outgoing-square = λ _ → refl
  }

compose-chain-maps : {first middle last : H.ShortComplex ℓ}
  → H.ChainMap first middle → H.ChainMap middle last → H.ChainMap first last
compose-chain-maps first-map second-map = record
  { onIncoming = compGroupHom F.onIncoming G.onIncoming
  ; onMiddle = compGroupHom F.onMiddle G.onMiddle
  ; onOutgoing = compGroupHom F.onOutgoing G.onOutgoing
  ; incoming-square = λ a → cong (G.onMiddle .fst) (F.incoming-square a)
      ∙ G.incoming-square (F.onIncoming .fst a)
  ; outgoing-square = λ a → cong (G.onOutgoing .fst) (F.outgoing-square a)
      ∙ G.outgoing-square (F.onMiddle .fst a)
  }
  where
  module F = H.ChainMap first-map
  module G = H.ChainMap second-map

identity-window-map : (window : SecondaryWindow ℓ) → SecondaryWindowMap window window
identity-window-map window = record
  { source-map = identity-chain-map (SecondaryWindow.source window)
  ; target-map = identity-chain-map (SecondaryWindow.target window)
  ; onB = idGroupHom
  ; onC = idGroupHom
  ; boundary-square = λ _ → refl
  ; step-square = λ _ → refl
  ; layer-square = λ _ → refl
  ; priorBoundary-square = λ _ → refl
  ; nextLayer-square = λ _ → refl
  }

compose-window-maps : {first middle last : SecondaryWindow ℓ}
  → SecondaryWindowMap first middle → SecondaryWindowMap middle last
  → SecondaryWindowMap first last
compose-window-maps first-map second-map = record
  { source-map = compose-chain-maps F.source-map G.source-map
  ; target-map = compose-chain-maps F.target-map G.target-map
  ; onB = compGroupHom F.onB G.onB
  ; onC = compGroupHom F.onC G.onC
  ; boundary-square = λ e → cong (G.onB .fst) (F.boundary-square e)
      ∙ G.boundary-square (FS.onMiddle .fst e)
  ; step-square = λ c → cong (G.onB .fst) (F.step-square c)
      ∙ G.step-square (F.onC .fst c)
  ; layer-square = λ c → cong (GT.onMiddle .fst) (F.layer-square c)
      ∙ G.layer-square (F.onC .fst c)
  ; priorBoundary-square = λ e → cong (G.onC .fst) (F.priorBoundary-square e)
      ∙ G.priorBoundary-square (FT.onIncoming .fst e)
  ; nextLayer-square = λ b → cong (GS.onOutgoing .fst) (F.nextLayer-square b)
      ∙ G.nextLayer-square (F.onB .fst b)
  }
  where
  module F = SecondaryWindowMap first-map
  module G = SecondaryWindowMap second-map
  module FS = H.ChainMap F.source-map
  module FT = H.ChainMap F.target-map
  module GS = H.ChainMap G.source-map
  module GT = H.ChainMap G.target-map

module Induced {first second : SecondaryWindow ℓ}
  (morphism : SecondaryWindowMap first second) where

  open SecondaryWindowMap morphism
  module F = Construction first
  module G = Construction second
  module Source = H.Induced source-map
  module Target = H.Induced target-map

  sourceHomologyMap : AbGroupHom F.SH.Homology G.SH.Homology
  sourceHomologyMap = Source.onHomologyHom

  targetHomologyMap : AbGroupHom F.TH.Homology G.TH.Homology
  targetHomologyMap = Target.onHomologyHom

  -- The target cycle itself is compared, not merely its underlying element.
  layer-cycle-natural : (c : SecondaryWindow.C first .fst)
    → Target.onCycles (F.layer-cycle c) ≡ G.layer-cycle (onC .fst c)
  layer-cycle-natural c = G.TH.cycle≡ (layer-square c)

  on-lift : (x : F.SH.Cycles .fst)
    → F.CycleLift x → G.CycleLift (Source.onCycles x)
  on-lift x (c , ic) = onC .fst c ,
    sym (step-square c) ∙ cong (onB .fst) ic ∙ boundary-square (x .fst)

  d2-natural-on-cycle : (x : F.SH.Cycles .fst)
    → Target.onHomology (F.d2 (F.SH.class x))
      ≡ G.d2 (Source.onHomology (F.SH.class x))
  d2-natural-on-cycle x = PT.rec (G.TH.Hg.is-set _ _)
    (λ lift → cong Target.onHomology (F.on-cycle-compute x lift)
      ∙ cong G.TH.class (layer-cycle-natural (lift .fst))
      ∙ sym (G.on-cycle-compute (Source.onCycles x) (on-lift x lift)))
    (F.lift-exists x)

  -- Quotient elimination takes place in equality in the target set.
  d2-natural : (x : F.SH.Homology .fst)
    → Target.onHomology (F.d2 x) ≡ G.d2 (Source.onHomology x)
  d2-natural = SQ.elimProp (λ _ → G.TH.Hg.is-set _ _)
    d2-natural-on-cycle

  -- This is an equality of actual AbGroup homomorphisms, with different
  -- source/target homology groups on the two sides of the window.
  d2-naturality-hom : compGroupHom F.d2Hom targetHomologyMap
    ≡ compGroupHom sourceHomologyMap G.d2Hom
  d2-naturality-hom = GroupHom≡ (funExt d2-natural)

