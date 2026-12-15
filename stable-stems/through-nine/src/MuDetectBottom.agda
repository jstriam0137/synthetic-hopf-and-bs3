{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MuDetectBottom where

-- For a Moore map into J₂(S⁴), null collapse would give a bottom
-- class in the fibre killed by eight. The fibre comparison reflects
-- this relation back to S⁴, where it forces period four.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Foundations.Path using (Square→compPath)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected using (isConnectedFunSubtr)
open import Cubical.Homotopy.Group.Base using (1π'; π'Gr; π'∘∙Hom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInjective)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import HopfKernel.AttachmentKernel using (post-surjective; post-injective)
open import StemSeven.JamesBottomConnectivity using (bottom-connected)
import StemSeven.JamesReading as J
open import MuDetect using (module M; B; four)
open IsGroupHom

F = J.Q.fib
L = π'Gr 6 (Ω (S₊∙ 5))
read = π'∘∙Hom 6 J.read-word
collapse = J.collapse
test : M.M →∙ J.stage → Type₀
test u = ∣ collapse ∘∙ u ∣₂ ≡ ∣ const∙ M.M (S₊∙ 8) ∣₂

private
  b = π'∘∙Hom 6 J.bottom
  forget : F →∙ J.stage
  forget = fst , refl
  output = compGroupHom (π'∘∙Hom 6 forget) read
  module U = M.Into F

  module Lifted (u : M.M →∙ J.stage) (p : collapse ∘∙ u ≡ const∙ _ _) where
    H : (x : typ M.M) → fst collapse (fst u x) ≡ pt (S₊∙ 8)
    H x i = fst (p i) x
    a = cong (fst collapse) (snd u)
    square : Square (a ∙ refl) refl (H (pt M.M)) refl
    square i j = snd (p i) j
    eq : H (pt M.M) ≡ a
    eq = rUnit _ ∙ Square→compPath square ∙ sym (rUnit _) ∙ sym (rUnit _)

    v : M.M →∙ F
    fst v x = fst u x , H x
    snd v = ΣPathP (snd u , subst (λ q → PathP (λ i → fst collapse (snd u i) ≡ pt (S₊∙ 8)) q refl)
      (sym eq) (λ i j → a (i ∨ j)))

    over : forget ∘∙ v ≡ u
    over = ΣPathP (refl , sym (rUnit (snd u)))

  abstract
    fibre : (x : fst (π'Gr 6 F)) → pos 8 ℤ[ π'Gr 6 F ]· x ≡ 1π' 7 →
      pos 4 ℤ[ π'Gr 6 F ]· x ≡ 1π' 7
    fibre x h = PT.rec (ST.squash₂ _ _) (λ { (z , p) →
      cong (pos 4 ℤ[ π'Gr 6 F ]·_) (sym p) ∙ sym (homPresℤ· b z (pos 4))
        ∙ cong (fst b) (four z (inj (pos 8 ℤ[ B ]· z) (homPresℤ· b z (pos 8)
          ∙ cong (pos 8 ℤ[ π'Gr 6 F ]·_) p ∙ h))) ∙ pres1 (snd b) })
      (post-surjective 6 J.bottom (isConnectedFunSubtr 8 3 _ bottom-connected) x)
      where
      inj : isInjective b
      inj = post-injective 6 J.bottom (isConnectedFunSubtr 9 2 _ bottom-connected)

    from-fibre : (v : M.M →∙ F) →
      pos 4 ℤ[ L ]· fst output ∣ v ∘∙ M.bottom ∣₂ ≡ 1π' 7
    from-fibre v = sym (homPresℤ· output x (pos 4))
      ∙ cong (fst output) (fibre x (U.obstruction x PT.∣ ∣ v ∣₂ , refl ∣₁)) ∙ pres1 (snd output)
      where
      x : fst (π'Gr 6 F)
      x = ∣ v ∘∙ M.bottom ∣₂

abstract
  bottom : (u : M.M →∙ J.stage) → test u →
    pos 4 ℤ[ L ]· fst read ∣ u ∘∙ M.bottom ∣₂ ≡ 1π' 7
  bottom u q = PT.rec (ST.squash₂ _ _) via (Iso.fun ST.PathIdTrunc₀Iso q)
    where
    via : collapse ∘∙ u ≡ const∙ _ _ → pos 4 ℤ[ L ]· fst read ∣ u ∘∙ M.bottom ∣₂ ≡ 1π' 7
    via p = cong (λ z → pos 4 ℤ[ L ]· fst read ∣ z ∣₂)
      (cong (_∘∙ M.bottom) (sym V.over) ∙ ∘∙-assoc forget V.v M.bottom) ∙ from-fibre V.v
      where module V = Lifted u p
