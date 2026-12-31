{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module RimProductColumns where

-- Compare the two products at the level where the mixed class and
-- the square first appear. The unused cell is in dimension 27.
open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (Iso; invIso; compIso; isoToEquiv)
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Sigma using (_×_; fiberProjIso)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
open import Cubical.HITs.Susp using (Susp; Susp^'; congSuspIso; congSuspEquiv)
open import Cubical.HITs.SmashProduct using (_⋀_; SuspSmashCommIso)
open import Cubical.HITs.Wedge using (_⋁_; ⋁↪; cofibInl-⋁)
open import Cubical.HITs.Pushout.PushoutProduct using (PushProd; _×̂_; isConnected×̂)
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Connected
open import TernaryCohomology
open import TernaryCone using (module Along)
open import TernarySuspension using (sphere)
open import TernaryComparisonRows
import SmashTwoSuspensions
import StemSeven.NineRunExcision

module At {T : Type₀} (e : T ≃ S₊ 19) (u : T → S₊ 10) where
  Z = P.cofib∙ u
  X = S₊∙ 7
  a : Unit → S₊ 7
  a _ = ptSn 7
  b : S₊ 10 → typ Z
  b = P.inr
  D = PushProd a b
  join : D → S₊ 7 × typ Z
  join = a ×̂ b

  abstract
    base : isConnectedFun 19 b
    base = inrConnected 19 (λ _ → tt) u (isConnected→isConnectedFun 19
      (isConnectedSubtr 19 1 (isConnectedRetractFromIso 20 (equivToIso e) (sphereConnected 19))))

    full : isConnectedFun 26 join
    full = isConnected×̂ {m = 7} {n = 19} {f = a} {g = b} (isConnectedPoint 7 (sphereConnected 7) _) base

    z : isConnected 11 (typ Z)
    z = isConnectedFun→isConnected 11
      (isConnectedFunCancel b (λ _ → tt) 10 (isConnectedFunSubtr 10 9 _ base)
        (isConnected→isConnectedFun 11 (sphereConnected 10)))

    connected : isConnected 8 D
    connected = connectedFunPresConnected 8 {f = join}
      (connectedFunPresConnected 8 {f = fst} (sphereConnected 7)
        (λ x → isConnectedRetractFromIso 8 (invIso (fiberProjIso _ (λ _ → typ Z) x))
          (isConnectedSubtr 8 3 z))) (isConnectedFunSubtr 8 18 _ full)

  private
    W = X ⋁ Z
    l : S₊ 7 → W
    l = P.inl
    m : W → S₊ 7 × typ Z
    m = ⋁↪ {A = X} {B = Z}
    bottom = isoToEquiv (cofibInl-⋁ {A = X} {B = Z})

    shift : (n : ℕ) → Iso (S₊∙ (2 + n) ⋀ Z) (Susp (Susp (Susp^' n (typ Z))))
    shift zero = SmashTwoSuspensions.For.two Z
    shift (suc n) = compIso (SuspSmashCommIso {A = S₊∙ (2 + n)} {B = Z}) (congSuspIso (shift n))

    top : P.cofib m ≃ Susp^' 7 (typ Z)
    top = isoToEquiv (shift 5)
    x = invEq e (ptSn 19)

    abstract
      z₁ : Quiet (typ Z) 1
      z₁ = low 0 (isConnectedSubtr 3 8 z)
      z₂ : Quiet (typ Z) 2
      z₂ = low 1 (isConnectedSubtr 4 7 z)
      z₃ : Quiet (typ Z) 3
      z₃ = low 2 (isConnectedSubtr 5 6 z)
      z₄ : Quiet (typ Z) 4
      z₄ = low 3 (isConnectedSubtr 6 5 z)
      z₅ : Quiet (typ Z) 5
      z₅ = low 4 (isConnectedSubtr 7 4 z)
      z₆ : Quiet (typ Z) 6
      z₆ = low 5 (isConnectedSubtr 8 3 z)
      z₇ : Quiet (typ Z) 7
      z₇ = low 6 (isConnectedSubtr 9 2 z)
      z₈ : Quiet (typ Z) 8
      z₈ = low 7 (isConnectedSubtr 10 1 z)
      z₉ : Quiet (typ Z) 9
      z₉ = low 8 (isConnectedSubtr 11 0 z)
      z₁₀ : Line (typ Z) 10
      z₁₀ = Along.left b 10 (through 10 b (isConnectedFunSubtr 12 7 _ base)) (sphere 9)

      z₁₁ : Quiet (typ Z) 11
      z₁₁ = Step.quiet u x 9 (high 9 0)
        (via 10 (invEquiv e) (low 9 (isConnectedSubtr 12 8 (sphereConnected 19))))
      z₁₂ : Quiet (typ Z) 12
      z₁₂ = Step.quiet u x 10 (high 9 1)
        (via 11 (invEquiv e) (low 10 (isConnectedSubtr 13 7 (sphereConnected 19))))
      z₁₃ : Quiet (typ Z) 13
      z₁₃ = Step.quiet u x 11 (high 9 2)
        (via 12 (invEquiv e) (low 11 (isConnectedSubtr 14 6 (sphereConnected 19))))
      z₁₄ : Quiet (typ Z) 14
      z₁₄ = Step.quiet u x 12 (high 9 3)
        (via 13 (invEquiv e) (low 12 (isConnectedSubtr 15 5 (sphereConnected 19))))
      z₁₅ : Quiet (typ Z) 15
      z₁₅ = Step.quiet u x 13 (high 9 4)
        (via 14 (invEquiv e) (low 13 (isConnectedSubtr 16 4 (sphereConnected 19))))
      z₁₆ : Quiet (typ Z) 16
      z₁₆ = Step.quiet u x 14 (high 9 5)
        (via 15 (invEquiv e) (low 14 (isConnectedSubtr 17 3 (sphereConnected 19))))
      z₁₇ : Quiet (typ Z) 17
      z₁₇ = Step.quiet u x 15 (high 9 6)
        (via 16 (invEquiv e) (low 15 (isConnectedSubtr 18 2 (sphereConnected 19))))
      z₁₈ : Quiet (typ Z) 18
      z₁₈ = Step.quiet u x 16 (high 9 7)
        (via 17 (invEquiv e) (low 16 (isConnectedSubtr 19 1 (sphereConnected 19))))
      z₁₉ : Quiet (typ Z) 19
      z₁₉ = Step.quiet u x 17 (high 9 8)
        (via 18 (invEquiv e) (low 17 (isConnectedSubtr 20 0 (sphereConnected 19))))
      z₂₀ : Line (typ Z) 20
      z₂₀ = Step.Above.down b (ptSn 10) 18 (compEquiv (Step.e u x 0) (congSuspEquiv e))
        (sphere 19) (high 9 8) (high 9 9)

      z₂₁ : Quiet (typ Z) 21
      z₂₁ = Step.quiet u x 19 (high 9 10) (via 20 (invEquiv e) (high 18 0))
      z₂₂ : Quiet (typ Z) 22
      z₂₂ = Step.quiet u x 20 (high 9 11) (via 21 (invEquiv e) (high 18 1))

      w₇ : Line W 7
      w₇ = Step.Above.both l (ptSn 7) 5 bottom z₇ z₈ (sphere 6)
      w₁₀ : Line W 10
      w₁₀ = Step.Above.down l (ptSn 7) 8 bottom z₁₀ (high 6 1) (high 6 2)
      w₂₀ : Line W 20
      w₂₀ = Step.Above.down l (ptSn 7) 18 bottom z₂₀ (high 6 11) (high 6 12)

      w₈ : Quiet W 8
      w₈ = Step.Above.vanish l (ptSn 7) 6 bottom z₈ (high 6 0)
      w₉ : Quiet W 9
      w₉ = Step.Above.vanish l (ptSn 7) 7 bottom z₉ (high 6 1)
      w₁₁ : Quiet W 11
      w₁₁ = Step.Above.vanish l (ptSn 7) 9 bottom z₁₁ (high 6 3)
      w₁₂ : Quiet W 12
      w₁₂ = Step.Above.vanish l (ptSn 7) 10 bottom z₁₂ (high 6 4)
      w₁₃ : Quiet W 13
      w₁₃ = Step.Above.vanish l (ptSn 7) 11 bottom z₁₃ (high 6 5)
      w₁₄ : Quiet W 14
      w₁₄ = Step.Above.vanish l (ptSn 7) 12 bottom z₁₄ (high 6 6)
      w₁₅ : Quiet W 15
      w₁₅ = Step.Above.vanish l (ptSn 7) 13 bottom z₁₅ (high 6 7)
      w₁₆ : Quiet W 16
      w₁₆ = Step.Above.vanish l (ptSn 7) 14 bottom z₁₆ (high 6 8)
      w₁₇ : Quiet W 17
      w₁₇ = Step.Above.vanish l (ptSn 7) 15 bottom z₁₇ (high 6 9)
      w₁₈ : Quiet W 18
      w₁₈ = Step.Above.vanish l (ptSn 7) 16 bottom z₁₈ (high 6 10)
      w₁₉ : Quiet W 19
      w₁₉ = Step.Above.vanish l (ptSn 7) 17 bottom z₁₉ (high 6 11)

      w₂₁ : Quiet W 21
      w₂₁ = Step.Above.vanish l (ptSn 7) 19 bottom z₂₁ (high 6 13)
      w₂₂ : Quiet W 22
      w₂₂ = Step.Above.vanish l (ptSn 7) 20 bottom z₂₂ (high 6 14)

    restrict : (n : ℕ) → Bij join n → Quiet (S₊ 7 × typ Z) n → Quiet D n
    restrict n r t A p = isOfHLevelRespectEquiv 0 (pull {n = n} {A} join , r A p) (t A p)

  abstract
    column₇ : Line D 7
    column₇ = Along.right join 7 (through 7 join (isConnectedFunSubtr 9 17 _ full))
      (Step.Above.both m (l (ptSn 7)) 5 top
        (low 6 (isConnectedSubtr 9 9 (Cubical.Homotopy.Connected.isConnectedSusp 17 (StemSeven.NineRunExcision.c-up 6 11 z)))) (shifted 7 0 (typ Z) z₁) w₇)

    column₈ : Quiet D 8
    column₈ = restrict 8 (through 8 join (isConnectedFunSubtr 10 16 _ full))
      (Step.Above.vanish m (l (ptSn 7)) 6 top (shifted 7 0 (typ Z) z₁) w₈)

    column₉ : Quiet D 9
    column₉ = restrict 9 (through 9 join (isConnectedFunSubtr 11 15 _ full))
      (Step.Above.vanish m (l (ptSn 7)) 7 top (shifted 7 1 (typ Z) z₂) w₉)

    column₁₀ : Line D 10
    column₁₀ = Along.right join 10 (through 10 join (isConnectedFunSubtr 12 14 _ full))
      (Step.Above.both m (l (ptSn 7)) 8 top
        (shifted 7 2 (typ Z) z₃) (shifted 7 3 (typ Z) z₄) w₁₀)

    column₁₁ : Quiet D 11
    column₁₁ = restrict 11 (through 11 join (isConnectedFunSubtr 13 13 _ full))
      (Step.Above.vanish m (l (ptSn 7)) 9 top (shifted 7 3 (typ Z) z₄) w₁₁)

    column₁₂ : Quiet D 12
    column₁₂ = restrict 12 (through 12 join (isConnectedFunSubtr 14 12 _ full))
      (Step.Above.vanish m (l (ptSn 7)) 10 top (shifted 7 4 (typ Z) z₅) w₁₂)

    column₁₃ : Quiet D 13
    column₁₃ = restrict 13 (through 13 join (isConnectedFunSubtr 15 11 _ full))
      (Step.Above.vanish m (l (ptSn 7)) 11 top (shifted 7 5 (typ Z) z₆) w₁₃)

    column₁₄ : Quiet D 14
    column₁₄ = restrict 14 (through 14 join (isConnectedFunSubtr 16 10 _ full))
      (Step.Above.vanish m (l (ptSn 7)) 12 top (shifted 7 6 (typ Z) z₇) w₁₄)

    column₁₅ : Quiet D 15
    column₁₅ = restrict 15 (through 15 join (isConnectedFunSubtr 17 9 _ full))
      (Step.Above.vanish m (l (ptSn 7)) 13 top (shifted 7 7 (typ Z) z₈) w₁₅)

    column₁₆ : Quiet D 16
    column₁₆ = restrict 16 (through 16 join (isConnectedFunSubtr 18 8 _ full))
      (Step.Above.vanish m (l (ptSn 7)) 14 top (shifted 7 8 (typ Z) z₉) w₁₆)

    column₁₇ : Line D 17
    column₁₇ = Along.right join 17 (through 17 join (isConnectedFunSubtr 19 7 _ full))
      (Step.Above.down m (l (ptSn 7)) 15 top (lift 7 9 (typ Z) z₁₀) w₁₆ w₁₇)

    column₁₈ : Quiet D 18
    column₁₈ = restrict 18 (through 18 join (isConnectedFunSubtr 20 6 _ full))
      (Step.Above.vanish m (l (ptSn 7)) 16 top (shifted 7 10 (typ Z) z₁₁) w₁₈)

    column₁₉ : Quiet D 19
    column₁₉ = restrict 19 (through 19 join (isConnectedFunSubtr 21 5 _ full))
      (Step.Above.vanish m (l (ptSn 7)) 17 top (shifted 7 11 (typ Z) z₁₂) w₁₉)

    column₂₀ : Line D 20
    column₂₀ = Along.right join 20 (through 20 join (isConnectedFunSubtr 22 4 _ full))
      (Step.Above.both m (l (ptSn 7)) 18 top
        (shifted 7 12 (typ Z) z₁₃) (shifted 7 13 (typ Z) z₁₄) w₂₀)

    column₂₁ : Quiet D 21
    column₂₁ = restrict 21 (through 21 join (isConnectedFunSubtr 23 3 _ full))
      (Step.Above.vanish m (l (ptSn 7)) 19 top (shifted 7 13 (typ Z) z₁₄) w₂₁)

    column₂₂ : Quiet D 22
    column₂₂ = restrict 22 (through 22 join (isConnectedFunSubtr 24 2 _ full))
      (Step.Above.vanish m (l (ptSn 7)) 20 top (shifted 7 14 (typ Z) z₁₅) w₂₂)
