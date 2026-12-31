{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module TernaryWhiteheadFactor where

-- If the triple Whitehead product were divisible by three, any
-- lift of the degree-ten class into a ternary-valued homotopy
-- fibre would extend across S¹⁰ × S¹⁹ along with its square.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Loopspace using (Ω)
open import TernaryBottomTest using (Cubic)

private module TernaryFibreExponent where
  -- For a ternary-valued invariant on a sufficiently truncated base,
  -- every class in the fibre in the given degree is killed by three.
  -- Thus any lifted map kills triples regardless of the choice of lift.

  open import Cubical.Foundations.HLevels
  open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
  open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
  open import Cubical.Homotopy.Group.LES using (module π'LES)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
  open import HopfInvariantOne.SteenrodSource.Cubical.Homotopy.Connected
    using (isConnected→∙)
  import CubicSpherePowers

  module At (n : ℕ) {Y B : Pointed₀} (f : B →∙ Ω Y) (k : Cubic Y)
    (level : isOfHLevel (suc (suc n) + 0) (typ B)) where
    module F = π'LES f
    d = suc n
    G = π'Gr n F.fib
    private δ = F.B→fib n

    abstract
      trivial : (u : fst (π'Gr n B)) → u ≡ 1π' d
      trivial = S.elim (λ _ → S.isSetPathImplicit) λ g → cong S.∣_∣₂
        (isConnected→∙ {A = S₊∙ d} {B = B} (suc d) 0 (sphereConnected d) level g (const∙ _ _))

      exponent : (u : fst G) → pos 3 ℤ[ G ]· u ≡ 1π' d
      exponent u = T.rec (S.squash₂ _ _) (λ { (w , p) →
        cong (pos 3 ℤ[ G ]·_) (sym p) ∙ sym (homPresℤ· δ w (pos 3))
        ∙ cong (fst δ) (CubicSpherePowers.On.At.period Y k d w)
        ∙ IsGroupHom.pres1 (snd δ) })
        (F.Ker-fib→A⊂Im-B→fib n u (trivial (fst (F.fib→A n) u)))

    module Along {A : Pointed₀} (j : A →∙ F.fib) where
      r = π'∘∙Hom n j
      abstract
        kills : (x u : fst (π'Gr n A)) → pos 3 ℤ[ π'Gr n A ]· u ≡ x →
          fst r x ≡ 1π' d
        kills x u p = cong (fst r) (sym p) ∙ homPresℤ· r u (pos 3) ∙ exponent (fst r u)

open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.HLevels using (isOfHLevel)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn)
open import Cubical.Homotopy.Whitehead using ([_∣_])
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)

import WhiteheadProductCell

private
  A = S₊∙ 10
  ι = idfun∙ A
  module P = WhiteheadProductCell.At 8 17 ι [ ι ∣ ι ]

G = π'Gr 27 (S₊∙ 10)
value : fst G
value = S.∣ [ ι ∣ [ ι ∣ ι ] ] ∣₂

module At (Y : Pointed₀) (e : Cubic Y) (X : Type₀) (l : isOfHLevel 29 X)
  (Q : X → typ (Ω Y)) (j : S₊ 10 → Σ[ x ∈ X ] Q x ≡ refl) where
  module W = P.After j
  private
    module F = TernaryFibreExponent.At 27 {Y = Y} {B = X , fst (j (pt A))}
      (Q , snd (j (pt A))) e l
    module L = F.Along {A = A} (j , refl)

  abstract
    extend : (w : fst G) → pos 3 ℤ[ G ]· w ≡ value → T.∥ W.Extension ∥₁
    extend w p = T.map (λ h → W.extend (j (pt A)) (λ x → cong (λ z → fst z x) h))
      (Iso.fun S.PathIdTrunc₀Iso (L.kills value w p))
