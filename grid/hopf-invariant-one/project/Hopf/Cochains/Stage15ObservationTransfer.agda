{-# OPTIONS --safe --cubical --syntactic-equality=1 #-}
module Hopf.Cochains.Stage15ObservationTransfer where

-- Move a complete mixed wall observation through the literal stage15
-- product chart and ordinary region inclusions.  No point projection
-- replaces any of the nine retained cochain layers.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
import Hopf.Cochains.BoundedCochains as Core
import Hopf.Cochains.BoundedPost10 as Post

module Construction {ℓ : Level}
  (Cell : Type ℓ) (proper inclusive : Cell → Cell → Type ℓ)
  (weaken : {p q : Cell} → proper p q → inclusive p q)
  (rank : Cell → ℕ) where
  module C = Core.Construction Cell proper inclusive weaken rank
  module P = Post.Construction Cell proper inclusive weaken rank

  drop17to15 : {U : Cell → Type ℓ} {X : Type ℓ} → C.Cochain17 U X → C.Cochain15 U X
  drop17to15 s = C.lower16 (C.lower17 s)
  drop15to9 : {U : Cell → Type ℓ} {X : Type ℓ} → C.Cochain15 U X → C.Cochain9 U X
  drop15to9 s = C.lower10 (C.lower11 (C.lower12 (C.lower13 (C.lower14 (C.lower15 s)))))

  module Coefficients (X Y : Type ℓ) (h : X → Y) where
    after : (U : Cell → Type ℓ) → C.Cochain17 U X → C.Cochain9 U Y
    after U s = P.post9 U h (drop15to9 (drop17to15 s))

    abstract
      transfer : (U V W Z : Cell → Type ℓ)
        (uv : (p : Cell) → U p → V p) (vw : (p : Cell) → V p → W p)
        (uz : (p : Cell) → U p → Z p) (zw : (p : Cell) → Z p → W p)
        (agreement : Path ((p : Cell) → U p → W p)
          (λ p u → vw p (uv p u)) (λ p u → zw p (uz p u)))
        (raw : C.Cochain17 W X) (observed : C.Cochain9 Z Y)
        (equation : after Z (C.res17 zw raw) ≡ observed) →
        P.post9 U h (drop15to9 (C.res15 uv (drop17to15 (C.res17 vw raw)))) ≡
        C.res9 uz observed
      transfer U V W Z uv vw uz zw agreement raw observed equation =
        cong (after U)
          (C.res-compose17 uv vw raw
            ∙ cong (λ j → C.res17 j raw) agreement
            ∙ sym (C.res-compose17 uz zw raw))
          ∙ cong (C.res9 uz) equation
