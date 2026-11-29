{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.PathImageDiagram where

-- A small ordinary-Type presentation of the already supplied image
-- composition. Naming its intermediate points keeps concrete higher
-- path endpoints from being repeatedly unfolded by subsequent algebra.
open import Cubical.Foundations.Prelude
import SyntheticGeometry.BS3.Selected.PathImageComposition as Compose

record Pasting : Type₁ where
  field
    Source Target : Type₀
    source-start source-end : Source
    raw-end composite-end final-end : Target
    send : Source → Target
    first first′ : source-start ≡ source-end
    second second′ : send source-end ≡ raw-end
    sequential : send source-start ≡ composite-end
    direct : composite-end ≡ raw-end
    tail : raw-end ≡ final-end
    first-beta : first ≡ first′
    second-beta : second ≡ second′
    composition : cong send first ∙ second ≡ sequential ∙ direct

Result : Pasting → Type₀
Result d = cong (Pasting.send d) (Pasting.first′ d)
    ∙ (Pasting.second′ d ∙ Pasting.tail d)
  ≡ Pasting.sequential d ∙ Pasting.direct d ∙ Pasting.tail d

read : (d : Pasting) → Result d
read d = Compose.mapped-append (Pasting.send d)
  (Pasting.first d) (Pasting.first′ d) (Pasting.second d) (Pasting.second′ d)
  (Pasting.sequential d) (Pasting.direct d) (Pasting.tail d)
  (Pasting.first-beta d) (Pasting.second-beta d) (Pasting.composition d)
