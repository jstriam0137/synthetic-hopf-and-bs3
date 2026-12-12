{-# OPTIONS --safe --cubical #-}
module Hopf.Cochains.MixedSectionSpan17to9 where

-- One mixed map of the actual excision cone.  The incidence cube lives
-- in ordinary hProp-valued inclusions; only its first nine cochain layers
-- are observed.  No composite of two marked cochain packages is unfolded.

open import Cubical.Foundations.Prelude hiding (empty)
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ)
open import Hopf.Cochains.SectionPullback
import Hopf.Cochains.BoundedCochains as Core
import Hopf.Cochains.BoundedPost10 as Post
import Hopf.Cochains.RelativeExcision17 as Relative
import Hopf.Cochains.MarkedSuspension as Marked
import Hopf.Cochains.PostDropSectionSpan17to9 as PostDropBase
import Hopf.Cochains.MarkedSpanMap as Maps
import Hopf.Cochains.ObservedRestrictionPath as Paths

module Construction {ℓ : Level}
  (Cell : Type ℓ) (proper inclusive : Cell → Cell → Type ℓ)
  (weaken : {p q : Cell} → proper p q → inclusive p q)
  (reflexive : (p : Cell) → inclusive p p)
  (rank : Cell → ℕ) where

  module D = PostDropBase.Construction Cell proper inclusive weaken reflexive rank
    using (drop9; module W; module Coefficients)
  open D public using (drop9)
  module W = D.W
  module C = Core.Construction Cell proper inclusive weaken rank
    using (Cochain17; Cochain9; res17; res9)
  module F = Post.Construction Cell proper inclusive weaken rank using (post9)
  module R = Relative.Construction Cell proper inclusive weaken rank using (module Diagram)

  module Coefficients (X Y : Type ℓ) (h : X → Y) where
    module P = D.Coefficients X Y h using (after; module TX; module TY)
    open P public using (after)
    module TX = P.TX using (Sec; coverSquare)
    module TY = P.TY using (Sec; coverSquare; coverPullback)

    observe : (U V : Cell → Type ℓ) → ((p : Cell) → U p → V p) →
      C.Cochain17 V X → C.Cochain9 U Y
    observe U V j s = F.post9 U h (C.res9 {U = U} {V = V} j {X = X} (drop9 s))

    module Span (U L R O V M N P : W.Region)
      (old : W.CoverData U L R O) (new : W.CoverData V M N P)
      (uv : W.Inclusion V U) (lm : W.Inclusion M L)
      (rn : W.Inclusion N R) (op : W.Inclusion P O) where

      module Geometry = R.Diagram
        (W.holds U) (W.holds L) (W.holds R) (W.holds O)
        (W.holds V) (W.holds M) (W.holds N) (W.holds P)
        (W.prop U) (W.prop L) (W.prop R) (W.prop V)
        (W.leftIn old) (W.rightIn old) (W.overlapLeft old) (W.overlapRight old)
        (W.leftIn new) (W.rightIn new) (W.overlapLeft new) (W.overlapRight new)
        uv lm rn op
        using (oldPath; newPath; topLeftPath; topRightPath; leftEdgePath; rightEdgePath;
          rawLeft; rawMiddle; rawRight; rawComposite; rawNew; rawSquare)

      lbX : TX.Sec L → TX.Sec O
      lbX = C.res17 {U = W.holds O} {V = W.holds L} (W.overlapLeft old) {X = X}
      rbX : TX.Sec R → TX.Sec O
      rbX = C.res17 {U = W.holds O} {V = W.holds R} (W.overlapRight old) {X = X}
      targetLeft : TY.Sec M → TY.Sec P
      targetLeft = C.res9 {U = W.holds P} {V = W.holds M} (W.overlapLeft new) {X = Y}
      targetRight : TY.Sec N → TY.Sec P
      targetRight = C.res9 {U = W.holds P} {V = W.holds N} (W.overlapRight new) {X = Y}

      mapL : TX.Sec L → TY.Sec M
      mapL = observe (W.holds M) (W.holds L) lm
      mapR : TX.Sec R → TY.Sec N
      mapR = observe (W.holds N) (W.holds R) rn
      mapO : TX.Sec O → TY.Sec P
      mapO = observe (W.holds P) (W.holds O) op
      restrictU : TX.Sec U → TY.Sec V
      restrictU = observe (W.holds V) (W.holds U) uv

      leftSquare : (s : TX.Sec L) → mapO (lbX s) ≡ targetLeft (mapL s)
      leftSquare s i = observe (W.holds P) (W.holds L) (Geometry.leftEdgePath i) s
      rightSquare : (s : TX.Sec R) → mapO (rbX s) ≡ targetRight (mapR s)
      rightSquare s i = observe (W.holds P) (W.holds R) (Geometry.rightEdgePath i) s

      module MX = Marked.Marked lbX rbX
        using (Marks; reference; equator; constant; readMarks; meridianFunction)
      module MY = Marked.Marked targetLeft targetRight
        using (Marks; reference; equator; constant; readMarks; meridianFunction; module Comparison)
      module Map = Maps.Construction (TX.Sec L) (TX.Sec R) (TX.Sec O)
        (TY.Sec M) (TY.Sec N) (TY.Sec P) lbX rbX targetLeft targetRight
        mapL mapR mapO leftSquare rightSquare using (mapCone; imageMarks; imageReads)
      open Map public

      readX : TX.Sec U → Pullback lbX rbX
      readX = pullbackMap {A = TX.Sec U} {L = TX.Sec L} {R = TX.Sec R} {B = TX.Sec O}
        {lb = lbX} {rb = rbX}
        (C.res17 {U = W.holds L} {V = W.holds U} (W.leftIn old) {X = X})
        (C.res17 {U = W.holds R} {V = W.holds U} (W.rightIn old) {X = X})
        (TX.coverSquare {U = U} {L = L} {R = R} {O = O} old)
      readY : TY.Sec V → Pullback targetLeft targetRight
      readY = pullbackMap {A = TY.Sec V} {L = TY.Sec M} {R = TY.Sec N} {B = TY.Sec P}
        {lb = targetLeft} {rb = targetRight}
        (C.res9 {U = W.holds M} {V = W.holds V} (W.leftIn new) {X = Y})
        (C.res9 {U = W.holds N} {V = W.holds V} (W.rightIn new) {X = Y})
        (TY.coverSquare {U = V} {L = M} {R = N} {O = P} new)
      readYEquiv : TY.Sec V ≃ Pullback targetLeft targetRight
      readYEquiv = readY , TY.coverPullback {U = V} {L = M} {R = N} {O = P} new

      topLeft : (s : TX.Sec U) → fst (mapCone (readX s)) ≡ fst (readY (restrictU s))
      topLeft s i = observe (W.holds M) (W.holds U) (Geometry.topLeftPath i) s
      topRight : (s : TX.Sec U) → fst (snd (mapCone (readX s))) ≡ fst (snd (readY (restrictU s)))
      topRight s i = observe (W.holds N) (W.holds U) (Geometry.topRightPath i) s

      matching : (s : TX.Sec U) → targetLeft (fst (mapCone (readX s))) ≡ targetRight (fst (snd (mapCone (readX s))))
      matching s = snd (snd (mapCone (readX s)))

      module At (s : TX.Sec U) where
        observation : W.Inclusion P U → TY.Sec P
        observation j = observe (W.holds P) (W.holds U) j s

        Family : I → Type ℓ
        Family i = targetLeft (topLeft s i) ≡ targetRight (topRight s i)

        rawMapped : Family i0
        rawMapped = cong observation Geometry.rawComposite
        final : Family i1
        final = snd (snd (readY (restrictU s)))

        abstract
          mappedComposite : rawMapped ≡ matching s
          mappedComposite = Paths.mappedComposite (W.Inclusion P U) (TY.Sec P)
            observation
            (λ p q → W.leftIn old p (W.overlapLeft old p (op p q)))
            (λ p q → W.leftIn old p (lm p (W.overlapLeft new p q)))
            (λ p q → W.rightIn old p (W.overlapRight old p (op p q)))
            (λ p q → W.rightIn old p (rn p (W.overlapRight new p q)))
            Geometry.rawLeft Geometry.rawMiddle Geometry.rawRight

          mappedSquare : PathP Family rawMapped final
          mappedSquare i j = observation (Geometry.rawSquare i j)

        matchingSquare : PathP Family (matching s) final
        matchingSquare = Paths.changeStart Family (matching s) rawMapped final
          (sym mappedComposite) mappedSquare

      abstract
        restrictionSquare : (s : TX.Sec U) → mapCone (readX s) ≡ readY (restrictU s)
        restrictionSquare s i = topLeft s i , topRight s i , At.matchingSquare s i

      -- Stable cone-type names used by the generic reference-comparison layer.
      module Restrict where
        lb : TX.Sec L → TX.Sec O
        lb = lbX
        rb : TX.Sec R → TX.Sec O
        rb = rbX
      module Finish where
        lbY : TY.Sec M → TY.Sec P
        lbY = targetLeft
        rbY : TY.Sec N → TY.Sec P
        rbY = targetRight
